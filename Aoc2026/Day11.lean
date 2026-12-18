import Aoc2026.Common.Input

import Std.Data.HashSet

inductive EInt
| negInf : EInt
| finite : Int64 → EInt
| posInf : EInt
deriving Ord, Repr

instance : LT EInt := LT.ofOrd EInt
instance (n : Nat) : OfNat EInt n where
  ofNat := .finite (Int64.ofNat n)

instance : Neg EInt where
  neg
  | .finite n => .finite (-n)
  | .negInf => .posInf
  | .posInf => .negInf

instance : Coe Int64 EInt where
  coe := EInt.finite

instance : Add EInt where
  add
  | .negInf, .posInf => 0
  | .posInf, .negInf => 0
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .finite a, .finite b => .finite (a+b)

instance : Sub EInt where
  sub
  | .negInf, .negInf => 0
  | .posInf, .posInf => 0
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .finite a, .finite b => .finite (a-b)

instance : LE EInt := LE.ofOrd EInt
instance : Max EInt := Max.leftLeaningOfLE EInt
instance : Min EInt := Min.leftLeaningOfLE EInt

abbrev Branch := Vector EInt 2

structure Range where
  lo : Int64
  hi : Int64
  deriving Inhabited, Repr

instance : ToString Range where
  toString
  | ⟨a, b⟩ => s!"[{a} {b}]"

abbrev Ranges := Array Range

inductive Cond
| any : Cond
| gt : Int64 → Cond
| lt : Int64 → Cond
deriving Repr, Inhabited

def Cond.isTrue (cond : Cond) (x : Int64) : Bool :=
  match cond with
  | .any => true
  | .gt y => x > y
  | .lt y => x < y

inductive Instr
| add : Int64 → Cond → Instr
| sub : Int64 → Cond → Instr
deriving Repr, Inhabited

def Instr.apply (acc : Int64) (instr : Instr) : Int64 :=
  match instr with
  | .add x cond => if cond.isTrue acc then acc + x else acc
  | .sub x cond => if cond.isTrue acc then x - acc else acc

def Instr.invert (y : Int64) (instr : Instr) : Vector (Option Int64) 2 :=
  let (inverted, cond) := match instr with
  | .add x cond => (y - x, cond)
  | .sub x cond => (x - y, cond)
  if cond.isTrue inverted && !cond.isTrue y then #v[y, inverted]
  else if !cond.isTrue y then #v[y, none]
  else if cond.isTrue inverted then #v[none, inverted]
  else #v[none, none]

def Instr.branches (self : Instr) : Vector (Option Branch) 2 :=
  -- return the limits in the y axis of the (at most) two branches of the function (hence x limits of the inverse)
  -- first item is the "else" branch, second is the "if" branch of the condition
  -- item's limits are flipped if the branch is decreasing.
  match self with
  | .add _ (.any) =>
    #v[
      none,
      some #v[.negInf, .posInf]
    ]
  | .add x (.gt y) =>
    #v[
      some #v[.negInf, y],
      some #v[y + x + 1, .posInf],
    ]
  | .add x (.lt y) =>
    #v[
      some #v[y, .posInf],
      some #v[.negInf, y + x - 1],
    ]
  | .sub _ (.any) =>
    #v[
      none,
      some #v[.posInf, .negInf],
    ]
  | .sub x (.gt y) =>
    #v[
      some #v[.negInf, y],
      some #v[x - y + 1, .negInf],
    ]
  | .sub x (.lt y) =>
    #v[
      some #v[y, .posInf],
      some #v[.posInf, x - y - 1],
    ]

def toInt64 (x : EInt) : Int64 :=
  match x with
  | .finite x => x
  | _ => 0

def restrict (range : Option Range) (branch : Option Branch) : Option Range :=
  match (range, branch) with
  | (none, _) => none
  | (_, none) => none
  | (some ⟨lo, hi⟩, some branch) =>
    let (brLo, brHi) := (branch[0], branch[1])
    let (brLo, brHi) := if brLo ≤ brHi then (brLo, brHi) else (brHi, brLo)
    if lo > brHi || hi < brLo then
      none
    else
      some ⟨(toInt64 (max (lo : EInt) brLo)), (toInt64 (min (hi : EInt) brHi))⟩

def Instr.invertR (range : Range) (instr : Instr) : Array (Option Range) :=
  let branches := instr.branches
  let r1 := restrict range branches[0]
  let r2 := restrict range branches[1]
  let fr2 : Option Range := match (r2, instr) with
    | (none, _) => none
    | (some ⟨a, b⟩, .add x _) => some ⟨(a - x), (b - x)⟩
    | (some ⟨a, b⟩, .sub x _) => some ⟨(x - a), (x - b)⟩
  #[r1, fr2]

def normalise (range : Array (Option Range)) : Ranges :=
  range.filterMap (match · with
    | none => none
    | some ⟨a, b⟩ => if a ≤ b then some ⟨a, b⟩ else some ⟨b, a⟩
  )

def merge (ranges : Ranges) : Ranges := Id.run do
  if ranges = #[] then
    return #[]
  let mut result := #[ranges[0]!]
  let mut r1 := ranges[0]!

  for r2 in ranges.extract 1 ranges.size do
    match r1, r2 with
    | ⟨a1, b1⟩, ⟨a2, b2⟩ =>
      if a2 ≤ (b1 + 1) then
        r1 := ⟨a1, b2⟩
        result := result.set! (result.size - 1) r1
      else
        r1 := r2
        result := result.append #[r2]
  return result

def Instr.invertAll (instr : Instr) (ranges : Ranges) : Ranges :=
  -- Run one step of the inversion process, going backwards through a single instruction
  -- then normalise and merge overlapping ranges.
  let result := ranges.flatMap (fun r => instr.invertR r)
  |> normalise
  |>.qsort (fun a b => a.1 ≤ b.1)
  |> merge

  result

def parse (line : String) : Option Instr := do
  guard (!line.isEmpty)
  let words := line.splitOn.toArray
  let cond := if words.size > 5 then
      if words[7]! = "<" then
        Cond.lt words[8]!.toInt!.toInt64
      else
        Cond.gt words[8]!.toInt!.toInt64
    else
      Cond.any

  if words[3]! = "+" then
    return .add words[4]!.toInt!.toInt64 cond
  else
    return .sub words[2]!.toInt!.toInt64 cond

def main (args : List String) : IO Unit := do
  let program <- parseInputLines args[0]! parse

  IO.println (program.foldl Instr.apply 2026)

  IO.println (
    program.foldr Instr.invertAll #[⟨2026, 2026⟩]
    |>.map (fun ⟨a, b⟩ => b - a + 1)
    |> Array.sum
  )
