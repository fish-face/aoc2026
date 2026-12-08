import Aoc2026.Common.Input
import Std.Data.HashSet
import Std.Data.HashMap

open Std (HashMap)
open Std (HashSet)

abbrev Pos := Int × Int
abbrev Matrix := Array (Array Rat)

local instance : Add Pos where
  add
    | (x, y), (dx, dy) => (x + dx, y + dy)

local instance : HDiv Pos Nat Pos where
  hDiv
    | (x, y), q => (x/q, y/q)

inductive Instruction : Type where
  | Abs : Pos → Instruction
  | Rel : String → Pos → Instruction
  | Btw : String → String → Instruction
  deriving Repr, Inhabited

def parseCoord (s : String) : Pos :=
  let coords := s.splitOn ","
    |>.map (String.dropWhile · (fun c => c = '+'))
    |>.map String.Slice.toInt!
  (coords[0]!, coords[1]!)

def parseLine (line : String) : Option (String × Instruction) :=
  let words := line.splitOn
  match h : words.length with
  | 4 => some (words[0], .Abs (parseCoord words[3]))
  | 5 => some (words[0], .Rel words[4] (parseCoord words[2]))
  | 6 => some (words[0], .Btw words[3] words[5])
  | _ => none

def mkMatrix (lines : List (String × Instruction)) (ids : HashMap String Nat) (proj : Pos → Int) : Matrix := Id.run do
  let n := ids.size
  let size := n + 1

  let mut matrix : Matrix := .replicate lines.length (.replicate size 0)

  /-
  set up a matrix equation A.x = y. Considering only x coordinates:
    X is at a,_
  results in an equation 0 * A.x + ... + 1*X.x + ... + 0 * Z.x = a
    X is +a,_ from Y
  results in an equation 0 * A.x + ... + 1*X.x - 1 * Y.x  + ... = a
    X is between A and B
  resutls in an equation X.x = 0.5 * A.x + 0.5 * B.x
  -/
  for ((label, instr), i) in lines.zipIdx do
    let col := ids[label]!
    -- set the diagonal entry to 1
    matrix := matrix.modify i (·.set! col 1)
    match instr with
    | .Abs p =>
      matrix := matrix.modify i (·.set! n (.ofInt (proj p)))
    | .Rel label p =>
      let col := ids[label]!
      matrix := matrix.modify i (·.set! col (-1))
      -- -1 * Y
      matrix := matrix.modify i (·.set! n (.ofInt (proj p)))
    | .Btw label_a label_b =>
      matrix := matrix.modify i (·.set! ids[label_a]! (mkRat (-1) 2))
      matrix := matrix.modify i (·.set! ids[label_b]! (mkRat (-1) 2))

  matrix

def ge (A : Matrix) : Matrix := Id.run do
  let mut A := A
  let m := A.size
  let n := A[0]!.size

  -- let mut h := 0
  -- let mut k := 0

  let mut lead := 0

  for r in [0:m] do
    if lead ≥ n then
      break

    let mut i := r
    while A[i]![lead]! = 0 do
      i := i + 1
      if i = m then
        i := r
        lead := lead + 1
        if lead = n then
          return A
    A := A.swapIfInBounds i r

    let d := A[r]![lead]!
    if d != 0 then
      -- for item in mat[r].mitems do
      --   item /= d
      -- A := A.modify i (·.set! k 0)
      A := A.modify r (·.map (fun v => v / d))

    for j in [0:m] do
      -- dbg_trace s!"j {j}"
      if j ≠ r then
        let v := A[j]![lead]!
        if v ≠ 0 then
          for c in [0:n] do
            let u := A[r]![c]!
            A := A.modify j (·.modify c (fun w => w - u * v))

    lead := lead + 1

  -- while h < m ∧ k < n do
  --   let mut i_pivot := h
  --   while i_pivot < m ∧ A[i_pivot]![k]! = 0 do
  --     i_pivot := i_pivot + 1
  --   if i_pivot = m then
  --     k := k + 1
  --   else
  --     A := A.swapIfInBounds h i_pivot
  --     for i in [h + 1:m] do
  --       let q := A[i]![k]! / A[h]![k]!
  --       A := A.modify i (·.set! k 0)
  --       for j in [k + 1:n] do
  --         A := A.modify i (·.set! j (A[i]![j]! - A[h]![j]! * q))
  --     h := h + 1
  --     k := k + 1
  A

partial def main (args : List String) : IO Unit := do
  let lines <- parseInputLines args[0]! parseLine

  -- let lookup := HashMap.ofList lines
  let mut ids := HashMap.emptyWithCapacity 1000
  let mut n := 0
  let mut i := 0

  for (label, instr) in lines do
    ids := ids.insertIfNew label ids.size
    i := i + 1
    n := ids.size
    match instr with
    | .Rel label _ =>
      ids := ids.insertIfNew label ids.size
      n := ids.size
    | .Btw label_a label_b =>
      ids := ids.insertIfNew label_a ids.size
      ids := ids.insertIfNew label_b ids.size
      n := ids.size
    | _ => continue

--   let rec eval (label : String) : Pos :=
--     match lookup[label]? with
--     | some (.Abs p) => p
--     | some (.Rel label' p) => (eval label') + p
--     | some (.Btw label_a label_b) => ((eval label_a) + (eval label_b)) / 2
--     | none => panic! label
--
--   IO.println (eval "SHOVEL")

  let matrix_x := mkMatrix lines ids Prod.fst
  let matrix_y := mkMatrix lines ids Prod.snd

  let solved_x := ge matrix_x
  let solved_y := ge matrix_y

  let row_x := solved_x.find? (fun row => row[ids["SHOVEL"]!]! = 1)
  let row_y := solved_y.find? (fun row => row[ids["SHOVEL"]!]! = 1)
  IO.println s!"{row_x.get![n]!},{row_y.get![n]!}"

  let row_x := solved_x.find? (fun row => row[ids["X"]!]! = 1)
  let row_y := solved_y.find? (fun row => row[ids["X"]!]! = 1)
  IO.println s!"{row_x.get![n]!},{row_y.get![n]!}"
