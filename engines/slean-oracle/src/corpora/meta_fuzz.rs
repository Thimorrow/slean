//! `meta-fuzz` (spec 027 FR71): random questions to `Meta` in random order, thousands in one process, most of them more than once, each in
//! one of sixteen environments in which the same names mean something else, and under other options. The questions are those of a test of
//! ours, whose last command this file writes with numbers of its own.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use slean_base::random::Random;
use std::time::Duration;

/// The questions, and the command that asks them.
const QUESTIONS: &str =
    include_str!("../../../../tests/lean/meta/random_metavariable_contexts.lean");
const ASKS: &str = "\nrun_cmd ";

/// How many processes ask, and how many questions each.
const PROCESSES: usize = 60;
const EACH: usize = 10_000;

/// The seed when none is given (`--seed`; each full check gives a new one, spec 004 FR82).
const SEED: u64 = 0x5eed_0e1a_b0c4_2026;

/// How many different questions a process draws from, and how large their terms are, by its number's rest: the more there are, the seldomer one
/// comes back, and the more is read between.
const KINDS: [(usize, usize); 4] = [(300, 4), (1000, 6), (3000, 4), (30_000, 5)];

/// Process `i`.
fn program(seed: u64, i: usize) -> String {
    let (what, _) = QUESTIONS.split_once(ASKS).expect("its commands");
    let first = Random::of_case(seed, i as u64).below(1_000_000_000);
    let (most, size) = KINDS[i % KINDS.len()];
    format!(
        "{what}{ASKS}Elab.Command.liftCoreM (MF.inAnyOrder (seed := {first}) (n := {EACH}) (most := {most}) (size := {size}))\n"
    )
}

/// A question for which slean is known to take another count of names than stock Lean: the size of its terms, its line behind its place in the
/// process and up to the answer, and the two counts, stock Lean's and slean's.
///
/// Difference-Approved: coordinator, Dec 26 2026. The answer is the same. Why slean takes 16 names more isn't known (1.22.0 does so, too), and the
/// entry goes with the repair.
const KNOWN: &[(usize, &str, u64, u64)] =
    &[(4, "1114 in 11 under 1 says 372477705798065042", 135, 151)];

/// Whether stock Lean's line and slean's of a question in the process `id` differ in the count of names that is [`KNOWN`] of it and in nothing else.
pub fn is_known(id: &str, theirs: &str, ours: &str) -> bool {
    let process = id
        .strip_prefix("meta-fuzz/Q")
        .and_then(|i| i.strip_suffix(".lean"));
    let Some(i) = process.and_then(|i| i.parse::<usize>().ok()) else {
        return false;
    };
    let ((at, a), (there, b)) = match (theirs.split_once(": "), ours.split_once(": ")) {
        (Some(a), Some(b)) => (a, b),
        _ => return false,
    };
    let (_, size) = KINDS[i % KINDS.len()];
    let is = |(of, line, stock, slean): &(usize, &str, u64, u64)| {
        *of == size
            && a == format!("{line} with {stock} names")
            && b == format!("{line} with {slean} names")
    };
    at == there && KNOWN.iter().any(is)
}

pub struct MetaFuzz;

impl Corpus for MetaFuzz {
    fn name(&self) -> &'static str {
        "meta-fuzz"
    }

    fn description(&self) -> &'static str {
        "random questions to Meta in random order in one process, under other environments and options (spec 027 FR71): each answer compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = ctx.work.join("meta-fuzz");
        let seed = opts.seed.unwrap_or(SEED);
        let mut items = vec![];
        for i in 0..PROCESSES {
            let file = format!("Q{i:02}.lean");
            let id = format!("meta-fuzz/{file}");
            if !opts.selects(&id) {
                continue;
            }
            // One directory a process: each side runs in a fresh copy of it.
            let dir = root.join(format!("Q{i:02}"));
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = dir.join(&file);
            std::fs::write(&path, program(seed, i))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec![file],
                    },
                    expect: vec![],
                    output: OutputMode::Questions,
                    inputs: vec![path],
                    timeout: Duration::from_secs(600),
                }),
                cost: 20.0,
                serial: false,
            });
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{PROCESSES} processes of {EACH} questions each, from seed {seed}, under {}",
                root.display()
            )],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR71: a seed's processes ask the same on every run, other things than each other and than another seed's, and nothing but
    /// what their last command says.
    #[test]
    fn a_seeds_questions_are_the_same_on_every_run() {
        assert_eq!(program(SEED, 7), program(SEED, 7));
        assert_ne!(program(SEED, 7), program(SEED + 1, 7));
        assert_ne!(program(SEED, 7), program(SEED, 11));
        assert_eq!(program(SEED, 7).matches(ASKS).count(), 1);
    }

    /// spec 027 FR71: a known question is excused with exactly its two counts, in a process of its size. No other question is, nor the same one in
    /// another environment or under other options, nor another answer or count, nor the other way around.
    #[test]
    fn a_known_question_excuses_itself_alone() {
        for (size, line, stock, slean) in KNOWN {
            let i = KINDS.iter().position(|(_, s)| s == size).unwrap();
            let is =
                |i: usize, a: &str, b: &str| is_known(&format!("meta-fuzz/Q{i:02}.lean"), a, b);
            let of = |line: &str, names: u64| format!("1028: {line} with {names} names");
            let (a, b) = (of(line, *stock), of(line, *slean));
            assert!(is(i, &a, &b) && is(i + 4, &a, &b), "{a} | {b}");
            for other in [
                of(line, slean + 1),
                of(line, *stock),
                of(&line.replace("1114 in 11", "1115 in 11"), *slean),
                of(&line.replace(" in 11 ", " in 1 "), *slean),
                of(&line.replace(" under 1 ", " under 2 "), *slean),
                of(&format!("{line}1"), *slean),
                b.replacen("1028: ", "1029: ", 1),
                "1028: comes to the limit of heartbeats".into(),
            ] {
                assert_ne!(other, b);
                assert!(!is(i, &a, &other), "{other}");
            }
            assert!(!is(i, &b, &a) && !is(i, &b, &b));
            let another = KINDS.iter().position(|(_, s)| s != size).unwrap();
            assert!(!is(another, &a, &b));
            assert!(!is_known("goal-fuzz/G10.lean", &a, &b));
        }
    }
}
