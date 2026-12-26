import BigNumbers
open BigNumbers

/-!
`tie TRACE`: what the runtime and `mag` computed (`numbers_are_the_proved_ones`, `engines/slean-rt/src/nat.rs`), computed again by the functions that
are proved here, limb for limb, and by Lean's own definitions of the operations. A line has the operation, its operands and the answer: numbers as their
limbs, the lowest one first, integers with `+` or `-` before them, and counts, bits and orders as numbers.
-/

def β : Nat := 2 ^ 64

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

def limbs! (s : String) : IO (List Nat) := (words s).mapM nat!

def signed! (s : String) : IO (Bool × List Nat) := do
  match words s with
  | "+" :: ls => return (false, ← ls.mapM nat!)
  | "-" :: ls => return (true, ← ls.mapM nat!)
  | _ => throw (.userError s!"no sign: {s}")

def order : Ordering → Nat
  | .lt => 0 | .eq => 1 | .gt => 2

/-- An integer as `Int::from_parts` leaves it: without zeros above, and 0 without a sign. -/
def held (n : Bool × List Nat) : Bool × List Nat :=
  let m := norm n.2
  (n.1 && !m.isEmpty, m)

/-- Whether the answer `r` is what's proved, and what Lean defines. -/
def right (op a b r : String) : IO Bool := do
  let two (f : List Nat → List Nat → List Nat) (g : Nat → Nat → Nat) : IO Bool := do
    let (a, b, r) := (← limbs! a, ← limbs! b, ← limbs! r)
    return norm (f a b) == r && value β r == g (value β a) (value β b)
  let by_count (f : List Nat → Nat → List Nat) (g : Nat → Nat → Nat) : IO Bool := do
    let (a, k, r) := (← limbs! a, ← nat! b, ← limbs! r)
    return norm (f a k) == r && value β r == g (value β a) k
  let int (f : Bool × List Nat → Bool × List Nat → Bool × List Nat) (g : Int → Int → Int) : IO Bool := do
    let (a, b, r) := (← signed! a, ← signed! b, ← signed! r)
    return held (f a b) == r && toInt β r == g (toInt β a) (toInt β b)
  match op with
  | "add" => two (addMag β) (· + ·)
  | "sub" => two (natSub β) (· - ·)
  | "and" => two andMag (· &&& ·)
  | "or" => two orMag (· ||| ·)
  | "xor" => two xorMag (· ^^^ ·)
  | "shl" => by_count (shlMag 64) (· <<< ·)
  | "shr" => by_count (shrMag 64) (· >>> ·)
  | "bit" => do
    let (a, i, r) := (← limbs! a, ← nat! b, ← nat! r)
    return (bit 64 a i).toNat == r && ((value β a).testBit i).toNat == r
  | "div" => two (fun a b => match log2Exact 64 b with | some k => shrMag 64 a k | none => limbsOf β (value β a / value β b)) (· / ·)
  | "mod" => two (fun a b => match log2Exact 64 b with | some k => lowMag 64 a k | none => limbsOf β (value β a % value β b)) (· % ·)
  | "pow" => by_count (fun a e => limbsOf β (powMag 64 a e)) (· ^ ·)
  | "sqrt" => do
    let (a, r) := (← limbs! a, ← limbs! r)
    return sqrt (value β a) == value β r && value β r == Nat.sqrt (value β a)
  | "gcd" => do
    let (a, b, r) := (← limbs! a, ← limbs! b, ← limbs! r)
    return gcdMag 64 Nat.gcd a b == value β r && value β r == Nat.gcd (value β a) (value β b)
  | "cmp" => do
    let (a, b, r) := (← limbs! a, ← limbs! b, ← nat! r)
    return order (cmpMag a b) == r && order (compare (value β a) (value β b)) == r
  | "repr" => do
    let n := value β (← limbs! a)
    return BigNumbers.repr n == (if r == "" then none else some r) && (r == "" || r == toString n)
  | "toNat?" => return ((sliceToNat? a.toSlice).map toString).getD "none" == r
  | "int add" => int (intSum β · · false) (· + ·)
  | "int sub" => int (intSum β · · true) (· - ·)
  | "int tdiv" => int (fun a b => (a.1 != b.1, limbsOf β (value β a.2 / value β b.2))) Int.tdiv
  | "int tmod" => int (fun a b => (a.1, limbsOf β (value β a.2 % value β b.2))) Int.tmod
  | "int ediv" => int (fun a b => let (m, n) := (value β a.2, value β b.2); (a.1 != b.1, limbsOf β (if a.1 && m % n != 0 then m / n + 1 else m / n))) (· / ·)
  | "int emod" => int (fun a b => let (m, n) := (value β a.2, value β b.2); (false, limbsOf β (if a.1 && m % n != 0 then n - m % n else m % n))) (· % ·)
  | "int neg" => int (fun a _ => (!a.1, a.2)) (fun a _ => -a)
  | "int cmp" => do
    let (a, b, r) := (← signed! a, ← signed! b, ← nat! r)
    return order (intCmp a b) == r && order (compare (toInt β a) (toInt β b)) == r
  | _ => throw (.userError s!"no operation: {op}")

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut (steps, wrong) := (0, 0)
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let [op, a, b, r] := line.splitOn "," | throw (.userError s!"what is {line}?")
    steps := steps + 1
    unless ← right op a b r do
      wrong := wrong + 1
      IO.println s!"wrong: {line}"
  IO.println s!"{steps} operations; {wrong} differ"
  return if wrong == 0 then 0 else 1
