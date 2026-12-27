//! spec 014 FR16: `leanchecker` on the toolchain's own library. The tests link as the binary does
//! with `--features slean-runtime` (`cargo test -p slean-frontend --features slean-runtime --test
//! lazy`).

// The C entries of Lean's CaDiCaL bindings, which the binary links from slean-cadical.
use slean_base::name;
use slean_base::names::Name;
use slean_cadical as _;
use std::path::PathBuf;

/// Stock Lean's core library: slean's toolchain holds the core as a package pack, and no `.olean`
/// file.
fn library() -> Option<PathBuf> {
    slean_test_env::stock_lean().map(|p| p.join("lib/lean"))
}

/// spec 014 FR16: without `--fresh`, only the targets' constants (and the copies of the theorems
/// several modules declare) are decoded before the checks, the others when a check names one, and
/// the fast kernel accepts the module, as the reference does.
#[test]
fn only_the_targets_constants_are_decoded_before_the_checks() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Data.List.Lemmas").into();
    let c =
        slean_frontend::leanchecker::fast::check(&[lib], &[target], false, 4).expect("accepted");
    assert!(c.records > 100, "{c:?}");
    assert!(c.decoded.0 * 4 < c.decoded.1, "{c:?}");
}

/// spec 014 FR16, spec 017 FR53 (DEC-9 P2): with `--fresh`, a closure whose modules a package pack
/// holds (as a release's `lib/lean/core.slean` holds Lean's core, no `.olean` file beside it) is
/// read from the pack's rows, and the fast kernel accepts the same declarations as on the
/// modules' `.olean` files. The fast path failed on such a closure, and `leanchecker` replayed
/// every declaration on one thread instead.
#[test]
fn a_closure_a_package_pack_holds_is_read_from_its_rows() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Core").into();
    let from_files = slean_frontend::leanchecker::fast::check(
        std::slice::from_ref(&lib),
        &[target.clone()],
        true,
        4,
    )
    .expect("accepted from the .olean files");
    // The package pack of the target's closure, alone in its directory.
    let closure = slean_olean::closure::open_closure(
        &slean_olean::closure::in_library(&lib),
        std::slice::from_ref(&target),
    )
    .expect("the closure");
    let packs: Vec<slean_pack::raw::Pack> = closure
        .iter()
        .map(|m| {
            let bytes = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new())
                .expect("a module pack");
            slean_pack::raw::Pack::of_bytes(bytes).expect("its pack")
        })
        .collect();
    let package = slean_pack::merge::package_of(packs.iter()).expect("the package pack");
    let dir = std::env::temp_dir().join(format!("slean-lchk-package-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("Init")).expect("the pack's directory");
    std::fs::write(dir.join("core.slean"), package).expect("the package pack");
    let from_pack =
        slean_frontend::leanchecker::fast::check(std::slice::from_ref(&dir), &[target], true, 4);
    let _ = std::fs::remove_dir_all(&dir);
    let from_pack = from_pack.expect("accepted from the package pack");
    assert_eq!(from_pack.modules, from_files.modules, "{from_pack:?}");
    assert_eq!(from_pack.records, from_files.records, "{from_pack:?}");
    assert_eq!(from_pack.decoded, from_files.decoded, "{from_pack:?}");
}

/// The packs of the modules of `closure` that `held` takes: each module's own pack, as
/// slean-pack writes it from the module's `.olean` files.
fn module_packs(
    closure: &[slean_olean::closure::ClosureModule],
    held: impl Fn(&Name) -> bool,
) -> Vec<slean_pack::raw::Pack> {
    closure
        .iter()
        .filter(|m| held(&m.name))
        .map(|m| {
            let bytes = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new())
                .expect("a module pack");
            slean_pack::raw::Pack::of_bytes(bytes).expect("its pack")
        })
        .collect()
}

/// The closure of `target` in the toolchain's library `lib`, opened.
fn closure_of(lib: &std::path::Path, target: &Name) -> Vec<slean_olean::closure::ClosureModule> {
    slean_olean::closure::open_closure(
        &slean_olean::closure::in_library(lib),
        std::slice::from_ref(target),
    )
    .expect("the closure")
}

/// spec 014 FR16, spec 017 FR53, DEC-12: a closure whose modules several packs hold (a release's
/// `core.slean` with a package's own pack beside it, and a module's own `.slean` that overrides
/// them) is read from their rows, each pack's names through the ids the store gives them, and the
/// fast kernel accepts the same declarations as on the modules' `.olean` files, with `--fresh` and
/// without (a target a pack holds checked in the environment of its imports). The fast path declined
/// every such closure (one package pack at most, no module's own pack, no target in a pack without
/// `--fresh`), and `leanchecker` replayed every declaration on one thread instead.
#[test]
fn a_closure_several_packs_hold_is_read_from_their_rows() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Core").into();
    let closure = closure_of(&lib, &target);
    // `Init.Prelude` and the modules after it up to the middle of the closure in `core.slean`, the
    // others but the target in the pack of an install, the target in its own `.slean`.
    let half: std::collections::HashSet<Name> = closure[..closure.len() / 2]
        .iter()
        .map(|m| m.name.clone())
        .collect();
    let first = module_packs(&closure, |n| half.contains(n));
    let second = module_packs(&closure, |n| !half.contains(n) && *n != target);
    let scratch = std::env::temp_dir().join(format!("slean-lchk-packs-{}", std::process::id()));
    let dir = slean_base::layout::Layout::by_default("p", &scratch.join("p")).lib;
    std::fs::create_dir_all(dir.join("Init")).expect("the packs' directory");
    std::fs::write(
        dir.join("core.slean"),
        slean_pack::merge::package_of(first.iter()).expect("the first package pack"),
    )
    .expect("core.slean");
    std::fs::write(
        dir.join(slean_pack::cdn::install::PACK_FILE),
        slean_pack::merge::packages_of(second.iter().map(|pack| ("p", pack)))
            .expect("the second package pack"),
    )
    .expect("the second package pack's file");
    let own_bytes = slean_pack::adapter::module_pack(
        &target,
        &closure
            .iter()
            .find(|m| m.name == target)
            .expect("the target")
            .image,
        None,
        Vec::new(),
    )
    .expect("the target's own pack");
    std::fs::write(dir.join("Init").join("Core.slean"), own_bytes).expect("Init/Core.slean");
    for fresh in [true, false] {
        let from_files = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&lib),
            &[target.clone()],
            fresh,
            4,
        )
        .expect("accepted from the .olean files");
        let from_packs = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&dir),
            &[target.clone()],
            fresh,
            4,
        );
        let from_packs = match from_packs {
            Ok(c) => c,
            Err(e) => {
                let _ = std::fs::remove_dir_all(&scratch);
                panic!("fresh {fresh}: declined from the packs: {e:?}");
            }
        };
        assert_eq!(
            from_packs.modules, from_files.modules,
            "fresh {fresh}: {from_packs:?}"
        );
        assert_eq!(
            from_packs.records, from_files.records,
            "fresh {fresh}: {from_packs:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&scratch);
}

/// spec 010 FR58, spec 017 FR53, DEC-12: a closure whose every module is held in its own `.slean`
/// (a workspace slean built: a pack for each module, each of one row) is read from all of them,
/// their names mapped and their modules decoded on the threads the budget lends, and the fast
/// kernel accepts the same declarations as on the modules' `.olean` files, with `--fresh` and
/// without. Those packs were mapped and decoded one after another, a pack's own decoding having
/// one row to share out: OpenAI's BSD workspace (23,617 modules) ran on one core for minutes.
#[test]
fn a_closure_of_modules_own_packs_is_read_from_all_of_them() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Core").into();
    let closure = closure_of(&lib, &target);
    let dir = std::env::temp_dir().join(format!("slean-lchk-own-{}", std::process::id()));
    for m in &closure {
        let bytes = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new())
            .expect("a module pack");
        let at = slean_base::modname::path(&dir, &m.name, slean_base::part::Part::Slean);
        std::fs::create_dir_all(at.parent().expect("a directory")).expect("the module's directory");
        std::fs::write(at, bytes).expect("the module's own pack");
    }
    assert!(closure.len() > 2, "{}", closure.len());
    for fresh in [true, false] {
        let from_files = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&lib),
            &[target.clone()],
            fresh,
            4,
        )
        .expect("accepted from the .olean files");
        let from_packs = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&dir),
            &[target.clone()],
            fresh,
            4,
        );
        let from_packs = match from_packs {
            Ok(c) => c,
            Err(e) => {
                let _ = std::fs::remove_dir_all(&dir);
                panic!("fresh {fresh}: declined from the packs: {e:?}");
            }
        };
        assert_eq!(
            from_packs.modules, from_files.modules,
            "fresh {fresh}: {from_packs:?}"
        );
        assert_eq!(
            from_packs.records, from_files.records,
            "fresh {fresh}: {from_packs:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR90, FR91: what is wrong with a module that is checked is told whatever else is wrong: an import that
/// cannot be read, the module's own code gone or cut, its last part in another place. The replay's yes counts only
/// where nothing is wrong with the checked modules themselves.
#[test]
fn what_is_wrong_with_a_target_is_never_left_to_the_replay() {
    use slean_frontend::leanchecker::fast::{No, check};
    use slean_olean::writer::{Child, Compactor, ImageGraph};
    let Some(lib) = library() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-lchk-wrong-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("Init")).expect("the directory");
    let at = |f: &str| dir.join("Init").join(f);
    let put = |f: &str| {
        std::fs::copy(lib.join("Init").join(f), at(f)).expect("a file of the library");
    };
    let said = |fresh| {
        let target = name!("Init.Coe").into();
        match check(std::slice::from_ref(&dir), &[target], fresh, 4) {
            Ok(_) => "accepted",
            Err(No::Unknown(_)) => "the replay's",
            Err(No::Refused { .. }) => "refused",
            Err(No::Altered(_)) => "altered",
        }
    };
    assert_eq!(said(false), "refused", "a target that isn't there");
    for m in ["Prelude", "Coe"] {
        for part in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            put(&format!("{m}.{part}"));
        }
    }
    // The target's first part with another hash in the name of a constant, and its last part by itself, at an
    // address below the first's.
    let (wrong, low) = {
        let img = slean_olean::Image::open_module(&at("Coe.olean")).expect("Init.Coe");
        let (first, last) = (&img.parts()[0], &img.parts()[2]);
        let data = slean_olean::ModuleData::read(&img, first.root()).expect("its data");
        let mut wrong = std::fs::read(at("Coe.olean")).expect("Coe.olean");
        wrong[(data.const_names[0].0 - first.base()) as usize + 24] ^= 1;
        let h = last.header();
        let (graph, root) = (ImageGraph { img: &img }, Child::Obj(last.root()));
        let low = Compactor::new(first.base() - (1 << 30)).write_part(
            &graph,
            root,
            &h.lean_version,
            &h.githash,
            h.flags,
            h.version,
        );
        (wrong, low.expect("the last part"))
    };
    let write = |f: &str, b: &[u8]| std::fs::write(at(f), b).expect("a file");
    let remove = |f: &str| std::fs::remove_file(at(f)).expect("a file");
    // (each: what is done to the files besides, what a right target then gets, and with `--fresh`)
    let cases: [(&str, &dyn Fn(), [&str; 2], &str); 5] = [
        ("nothing", &|| (), ["accepted"; 2], "Coe.ir"),
        (
            "the import's code gone",
            &|| remove("Prelude.ir"),
            ["the replay's", "refused"],
            "Prelude.ir",
        ),
        (
            "its code gone",
            &|| remove("Coe.ir"),
            ["accepted", "refused"],
            "Coe.ir",
        ),
        (
            "its code cut",
            &|| write("Coe.ir", &[0; 100]),
            ["accepted", "refused"],
            "Coe.ir",
        ),
        (
            "its last part elsewhere",
            &|| write("Coe.olean.private", &low),
            ["refused"; 2],
            "Coe.olean.private",
        ),
    ];
    for (what, spoil, right, spoilt) in cases {
        spoil();
        put("Coe.olean");
        assert_eq!([said(false), said(true)], right, "{what}");
        write("Coe.olean", &wrong);
        for fresh in [false, true] {
            assert!(
                ["altered", "refused"].contains(&said(fresh)),
                "{what}: {}",
                said(fresh)
            );
        }
        put(spoilt);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The start of a program that writes modules with constants that no kernel has seen (they import none of each other but those
/// they say).
const MAKE: &str = r#"module
meta import all Lean.Environment
meta import Lean
open Lean
meta section

def thm (n : Name) (value : Expr) (type := mkConst ``False) : ConstantInfo :=
  .thmInfo { name := n, levelParams := [], type, value, all := [n] }

/-- Writes the module `m` with `imports`: `ds` as the kernel adds them, and `cs` as they are. -/
def make (m : Name) (imports : List Name) (cs : List ConstantInfo) (ds : List Declaration := []) : CoreM Unit := do
  let env ← importModules ((`Init.Prelude :: imports).map ({ module := · })).toArray {}
  let k ← ds.foldlM (fun k d => ofExceptKernelException (k.addDecl {} d)) (env.setMainModule m).toKernelEnv
  let k := cs.foldl Lean.Kernel.Environment.add k
  writeModule (Lean.Environment.setCheckedSync env k |>.setMainModule m) (m.toString ++ ".olean")

run_cmd Elab.Command.liftCoreM do
  searchPathRef.modify fun p => (("./" : System.FilePath) :: p : List System.FilePath)
  let c (n : Name) := mkConst n
"#;

/// A small library that official Lean wrote in the test's run by [`MAKE`] and a program's end: as `.olean` files, each module in a
/// pack of its own, as slean's builds hold them, and all in one pack with what they import.
struct Made {
    stock: PathBuf,
    dir: PathBuf,
    held: [Vec<PathBuf>; 3],
}

impl Made {
    fn by(program: &str, modules: &[&str]) -> Option<Made> {
        let stock = slean_test_env::stock_lean()?;
        let first = modules.first().expect("a module");
        let dir = std::env::temp_dir().join(format!("slean-lchk-{first}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("the directory");
        let lib = stock.join("lib/lean");
        let [own, one] = ["own", "one"].map(|d| dir.join(d));
        let held = [
            vec![dir.clone(), lib.clone()],
            vec![own.clone(), lib.clone()],
            vec![one.clone()],
        ];
        let made = Made { stock, dir, held };
        std::fs::write(made.dir.join("Make.lean"), [MAKE, program].concat()).expect("the program");
        let (right, said) = made.official("lean", &["Make.lean"]);
        assert!(right, "{said}");
        let [here, there] = [&made.dir, &lib].map(|d| slean_olean::closure::in_library(d));
        let names: Vec<Name> = modules.iter().map(Made::name).collect();
        let closure = slean_olean::closure::open_closure(&|m| here(m).or_else(|| there(m)), &names)
            .expect("the modules");
        std::fs::create_dir_all(&own).expect("the packs' directory");
        for m in closure.iter().filter(|m| here(&m.name).is_some()) {
            let pack = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new());
            let at = slean_base::modname::path(&own, &m.name, slean_base::part::Part::Slean);
            std::fs::write(at, pack.expect("a module's pack")).expect("the module's own pack");
        }
        std::fs::create_dir_all(one.join("Init")).expect("the pack's directory");
        let packs = module_packs(&closure, |_| true);
        let package = slean_pack::merge::package_of(packs.iter()).expect("one pack of all");
        std::fs::write(one.join("core.slean"), package).expect("one pack of all");
        Some(made)
    }

    fn name(m: &&str) -> Name {
        slean_base::names::printed(m).collect()
    }

    /// Whether official Lean's `tool` is content, and what it says.
    fn official(&self, tool: &str, args: &[&str]) -> (bool, String) {
        let mut c = slean_test_env::tools::users_command(self.stock.join("bin").join(tool));
        c.args(args).env("LEAN_PATH", &self.dir);
        let out = c
            .current_dir(&self.dir)
            .output()
            .expect("run official Lean");
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        let said = said + &String::from_utf8_lossy(&out.stderr);
        (out.status.success(), said)
    }

    /// Whether slean's fast check accepts `targets`, however the library is held.
    fn accepts(&self, targets: &[&str], fresh: bool) -> bool {
        let names: Vec<Name> = targets.iter().map(Made::name).collect();
        let check = slean_frontend::leanchecker::fast::check;
        let said = self.held.each_ref().map(|at| check(at, &names, fresh, 4));
        let yes = said.each_ref().map(Result::is_ok);
        assert!(
            yes == [true; 3] || yes == [false; 3],
            "{targets:?}: {said:?}"
        );
        yes[0]
    }

    /// Which of `modules` official `leanchecker` refuses by themselves, and which with `--fresh`. slean accepts exactly the others.
    fn refused<'m>(&self, modules: &[&'m str]) -> [Vec<&'m str>; 2] {
        [false, true].map(|fresh| {
            let mut wrong = modules.to_vec();
            wrong.retain(|m| {
                let args = [&["--fresh"][..usize::from(fresh)], &[*m]].concat();
                let right = self.official("leanchecker", &args).0;
                assert_eq!(self.accepts(&[m], fresh), right, "{args:?}");
                !right
            });
            wrong
        })
    }
}

impl Drop for Made {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// A program's end ([`MAKE`]): modules whose constants are all in `False`, each beside others of the same names.
const CIRCLES: &str = r#"
  let sorry_ := mkApp2 (mkConst ``sorryAx [0]) (c ``False) (c ``Bool.false)
  let defn (n : Name) (value : Expr) (all : List Name) : ConstantInfo :=
    .defnInfo { name := n, levelParams := [], type := c ``False, value, hints := .opaque, safety := .safe, all }
  make `R1 [] [thm `p sorry_, thm `q (c `p)]
  make `R2 [] [thm `p (c `q), thm `q (c `p)]
  make `R3 [`R1, `R2] [thm `bad (c `q)]
  -- one of the two in this module alone
  make `Q2 [] [thm `p (c `s), thm `s (c `p)]
  -- a circle of three
  make `S1 [] [thm `u sorry_, thm `v (c `u), thm `w (c `v)]
  make `S2 [] [thm `u (c `w), thm `v (c `u), thm `w (c `v)]
  -- one through a definition, which says that `p` is of its block
  make `D2 [] [defn `d (c `p) [`d, `p], thm `p (c `d)]
  make `D3 [`R1, `D2] [thm `bad (c `d)]
  -- one through two modules: only where all are added to one environment (`--fresh`)
  make `M0 [] [thm `p sorry_]
  make `M1 [] [thm `q sorry_, thm `p (c `q)]
  make `M2 [`M0] [thm `q (c `p)]
  make `M3 [`M0, `M1, `M2] [thm `bad (c `q)]
  -- none: other steps, and a theorem that an import has, too (`Replay` passes over it, whatever its proof is; but with
  -- `--fresh` it's the last copy, and rests on itself)
  make `T1 [] [thm `p sorry_, thm `r (c `p), thm `q (c `r)]
  make `T2 [`R1] [thm `p (c `s), thm `s (c `p)]
"#;

/// spec 014 FR16: no proof rests on itself by way of another module's copy, whether the modules are held in `.olean` files, each
/// in a pack of its own, or all in one. Two modules may have the same theorems; and where one of them proves `p` by `q` and `q`
/// by `p`, each of the two is right by the other module's. Official Lean adds a module's constants one after the other to those
/// that its imports have, and refuses such a module in any company; with `--fresh` it adds those of all modules, of each
/// theorem the last copy.
#[test]
fn no_proof_rests_on_itself_by_another_modules_copy() {
    let all = [
        "R1", "R2", "R3", "Q2", "S1", "S2", "D2", "D3", "M0", "M1", "M2", "M3", "T1", "T2",
    ];
    let Some(made) = Made::by(CIRCLES, &all) else {
        return;
    };
    let accepts = |targets: &[&str]| made.accepts(targets, false);
    // Each by itself, and with all that it imports.
    let wrong = made.refused(&all);
    let alone = ["R2", "Q2", "S2", "D2"];
    assert_eq!(wrong[0], alone, "what official Lean refuses");
    let with_all = ["R2", "R3", "Q2", "S2", "D2", "D3", "M3", "T2"];
    assert_eq!(wrong[1], with_all, "what it refuses with `--fresh`");
    // Several at once, in any order: official Lean checks each by itself.
    let right = |targets: &[&str]| !targets.iter().any(|m| wrong[0].contains(m));
    let sets: [&[&str]; 6] = [
        &["R1", "R2"],
        &["R1", "R2", "R3"],
        &["R1", "Q2"],
        &["S1", "S2"],
        &["R1", "D2", "D3"],
        &["R1", "T1", "T2"],
    ];
    for set in sets {
        for by in 0..set.len() {
            let mut some = set.to_vec();
            some.rotate_left(by);
            for _ in 0..2 {
                some.reverse();
                assert_eq!(accepts(&some), right(&some), "{some:?}");
            }
        }
    }
    let mut random = slean_base::random::Random::new(16);
    let mut refused = 0;
    for _ in 0..80 {
        let mut some: Vec<&str> = all.into_iter().filter(|_| random.chance(1, 3)).collect();
        random.shuffle(&mut some);
        if !some.is_empty() && !right(&some) {
            refused += 1;
            assert!(!accepts(&some), "{some:?}");
        }
    }
    assert!(refused > 40, "{refused} of 80 have a wrong one");
}

/// A program's end ([`MAKE`]): `E1` says that its type `I` has a constructor `I.c`, and has none; `E2`, which is right, has an `I.c`, of
/// another type. What `U1` says of `I` is right by eta if `I.c` is there.
const FORGED: &str = r#"
  let type_ : InductiveVal :=
    { name := `I, levelParams := [], type := .sort 1, numParams := 0, numIndices := 0, all := [`I], ctors := [`I.c],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  make `E1 [] [.inductInfo type_]
  make `E2 [] [] [.inductDecl [] 0 [{ name := `J, type := .sort 1, ctors := [{ name := `I.c, type := c `J }] }] false]
  let all (b : Expr) : Expr := .forallE `x (c `I) (.forallE `y (c `I) b .default) .default
  let eq := all (mkApp3 (mkConst ``Eq [1]) (c `I) (.bvar 1) (.bvar 0))
  let rfl_ := .lam `x (c `I) (.lam `y (c `I) (mkApp2 (mkConst ``rfl [1]) (c `I) (.bvar 1)) .default) .default
  make `U1 [`E1] [thm `u1 rfl_ eq]
  make `U2 [`E2] [thm `u2 (c ``True.intro) (c ``True)]
"#;

/// spec 014 FR16: a type's constructors, which no term names, are such as its module sees, whatever else is checked beside it. Of a
/// type whose constructor its module lacks, official Lean's `leanchecker` can say nothing (`unknown constant`).
#[test]
fn a_type_has_no_constructor_that_its_module_lacks() {
    let modules = ["E1", "E2", "U1", "U2"];
    let Some(made) = Made::by(FORGED, &modules) else {
        return;
    };
    let wrong = made.refused(&modules);
    assert_eq!(wrong[0], ["E1", "U1"], "what official Lean refuses");
    for company in [["U1", "U2"], ["U2", "U1"], ["U1", "E2"], ["E2", "U1"]] {
        assert!(!made.accepts(&company, false), "{company:?}");
    }
}
