import Aoc2026.Common.Input
import Std.Data.HashSet.Basic
import Std.Data.HashMap

open List
open ByteArray

open Std (HashSet)
open Std (HashMap)

inductive Button : Type
  | append : Nat → Button
  | mul : Nat → Button
  | div : Nat → Button
  | replace : Nat → Nat → Button
  | oct : Button
  | bksp : Button
  deriving Repr

-- TODO PERF: UInt8?
abbrev Stack := Array Nat

def ofByteArray (bs : ByteArray) : Button :=
  match bs[0]! with
  -- *
  | 42 => Button.mul (bs[1]! - 0x30).toNat
  -- /
  | 47 => Button.div (bs[1]! - 0x30).toNat
  -- o
  | 111 => Button.oct
  -- b
  | 98 => Button.bksp
  | c => if bs.size > 3 then
      Button.replace (c - 0x30).toNat (bs[3]! - 0x30).toNat
    else
      Button.append (c - 0x30).toNat

-- let memo_rec f =
  -- let h = Hashtbl.create 16 in
  -- let rec g x =
    -- try Hashtbl.find h x
    -- with Not_found ->
      -- let y = f g x in
      -- Hashtbl.add h x y;
      -- y
  -- in
  -- g

def memoize [BEq α] [Hashable α] (f : α → β) : α → StateM (HashMap α β) β :=
  let doIt (a : α) : StateM (HashMap α β) β := do
    let table : HashMap α β ← get
    match table.get? a with
    | none =>
      let b := (f a)
      modify (fun m => m.insert a b)
      return b
    | some b => return b
  doIt

-- def slowFib : Nat → Nat -- defines `slowFib`
--   | 0 => 1 -- matches zero and returns `1`
--   | 1 => 1 -- matches one and returns `1`
--   | n + 2 => slowFib (n + 1) + slowFib n -- matches a successor natural number and returns `slowFib (n + 1) + slowFib n`
--
-- def memoFib (n : Nat) : StateM (HashMap Nat Nat) Nat := do
--   let table ← get
--   match table.get? n with
--   | none =>
--     -- -- let result := match n with
--     -- match n with
--     -- | 0 =>
--       -- modify (fun m => m.insert n 1)
--       -- return 1
--     -- | 1 =>
--       -- modify (fun m => m.insert n 1)
--       -- return 1
--     -- | n + 2 => do
--       -- let a ← memoFib (n+1)
--       -- let b ← memoFib n
--       -- let result := a + b
--       -- modify (fun m => m.insert n result)
--       -- return result
--     let result := memoFibAux n
--     modify (fun m => m.insert n result)
--     return result
--   | some result => return result
--
-- def memoFibAux : Nat → StateM (HashMap Nat Nat) Nat -- defines `slowFib`
--   | 0 => 1 -- matches zero and returns `1`
--   | 1 => 1 -- matches one and returns `1`
--   | n + 2 => memoFib (n + 1) + memoFib n -- matches a successor natural number and returns `slowFib (n + 1) + slowFib n`
--
-- -- #eval ((memoize slowFib) 34).2
-- #eval (memoFib 100) |>.run' ∅

def toNum (stack : Stack) : Nat :=
  let (num, _) := stack.foldr (
    fun n (acc, place) => (acc + n * place, place * 10)
  ) (0, 1)
  num

def toArray (n : Nat) : Stack := Id.run do
  if n = 0 then
    #[0]
  else
    let mut stack := .emptyWithCapacity 100
    let mut n := n
    while n > 0 do
      -- TODO PERF: O(n); could insert at correct index initially
      stack := stack.insertIdx 0 (n % 10)
      n := n / 10
    stack

def octal (n : Nat) : Stack := Id.run do
  let mut stack := .emptyWithCapacity 100
  let mut n := n
  while n > 0 do
    stack := stack.insertIdx 0 (n % 8)
    n := n / 8
  stack

def apply (b : Button) (stack : Stack) : Stack :=
  /- TODO PERF: makes more sense to carry around a Nat and convert to array and back when needed,
      due to most operations wanting numerical form? -/
  let new := match b with
    | Button.append x => (if stack = #[0] then #[x] else stack.push x)
    | Button.mul x =>
      stack |> toNum |> (· * x) |> toArray
    | Button.div x =>
      stack |> toNum |> (· / x) |> toArray
    | Button.replace x y =>
      stack |> toNum |> toArray |> .map (fun a => if a = x then y else a)
    | Button.oct =>
      stack |> toNum |> octal
    | Button.bksp => stack.pop
  if new.size > 4 then
    stack
  else
    new

partial def findPossible (buttons : Array Button) (maxDepth : Nat) : Nat :=
  let rec doIt
    (buttons : Array Button)
    (queue : List (Stack × Nat))
    (d : Nat)
    (seen : HashMap Stack Nat)
    (possible : HashSet Nat) : (HashMap Stack Nat) × (HashSet Nat) := Id.run do
    let mut seen := seen
    let mut possible := possible
    for stack in queue do
      if seen.getD stack 0 >= d then
        (seen, possible)
      else
        let seen := seen.insert stack d
        match d with
        | 0 => (seen, possible)
        | n+1 =>
          for b in buttons do
            let stack' := apply b stack
            let val := toNum stack'
            -- dbg_trace s!"{stack} -> {repr b} -> {stack'} --> {val}"
            possible := possible.insert val
            (seen, possible) := doIt buttons stack' n seen possible
          -- dbg_trace possible.toArray
          (seen, possible)
  doIt buttons #[0] maxDepth (.emptyWithCapacity 10000) (.emptyWithCapacity 10000)
  |>.2
  |>.toList
  |>.sum

def main (args : List String) : IO Unit := do
  let input <- readInputB args[0]!
  let buttons := splitBytes input ' '.toUInt8
  |>.map (fun bs => bs.extract 1 (bs.size - 1))
  |>.map ofByteArray

  -- let mut possible : (Std.HashSet Nat) := .emptyWithCapacity 1000
  -- for a in buttons do
    -- for b in buttons do
      -- for c in buttons do
        -- let result := #[0] |> apply a |> apply b |> apply c |> toNum
        -- possible := possible.insert result
        -- -- IO.println s!"{repr a} {repr b} {repr c}"
        -- -- IO.println possible.toArray
--
   -- IO.println possible.toList.sum;
--
  IO.println (findPossible buttons 3)
  IO.println (findPossible buttons 14)

-- #eval (apply #[10] (Button.oct))
