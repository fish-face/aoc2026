import Aoc2026.Common.Input
import Aoc2026.Common.Vector
import Aoc2026.Common.Grid
import Std.Data.HashSet
import Std.Data.HashMap
import Std.Data.ByteSlice

open Std (HashMap)
open Std (HashSet)

structure Board where
  connections : Array (Array (Dirs))
  forbidden : Array (Array (Dirs))
  remaining : Nat

def countAvailable (p : Pos) (map : Array ByteArray) (w h : Nat) : UInt8 :=
  neighboursIn p w h
    |> Array.map (fun (x, y) =>
      let (dx, dy) := (x, y) - p
      let c := Char.ofUInt8 map[y.toNat]![x.toNat]!
      -- dbg_trace s!"{p}: {(dx, dy)} - {c}"
      match c with
      | '.' => 1
      | '#' => 0
      | 'F' => if dx = -1 ∨ dy = -1 then 1 else 0
      | '7' => if dx =  1 ∨ dy = -1 then 1 else 0
      | 'L' => if dx = -1 ∨ dy =  1 then 1 else 0
      | 'J' => if dx =  1 ∨ dy =  1 then 1 else 0
      | _ => panic s!"unexpected character {c} next to {p}"
    )
    |> Array.sum
    -- ((x, y) - p, Char.ofUInt8 map[y.toNat]![x.toNat]!)
    -- |> Array.map fun ((dx, dy), c) => match c with

open Dir

def connections (c : Char) : Array Dir :=
  match c with
  | 'F' => #[S, E]
  | '7' => #[S, W]
  | 'L' => #[N, E]
  | 'J' => #[N, W]
  | '-' => #[E, W]
  | '|' => #[N, S]
  | _ => panic s!"cannot get connections of {c}"

def charFromConnections (ds : Array Dir) : UInt8 :=
  Char.toUInt8 <| match ds with
  | #[S, E] => 'F'
  | #[S, W] => '7'
  | #[N, E] => 'L'
  | #[N, W] => 'J'
  | #[E, W] => '-'
  | #[S, N] => '|'
  | _ => panic s!"cannot get char for {repr ds}"

def fillTrace
    (p : Pos)
    (map : Array ByteArray)
    (w h : Nat)
    (changed : Bool)
    : (Array ByteArray) × Bool := Id.run do
  -- if p = (3, 0) then
  --   dbg_trace map
  if map[p.2.toNat]![p.1.toNat]! ≠ '.'.toUInt8 then
    return (map, changed)
  let availableConns := neighboursNSEWIn p w h
    |>.filterMap (fun (x, y) => do
      let c := Char.ofUInt8 map[y.toNat]![x.toNat]!
      let outgoing := match c with
      | '.' => #[N, S, E, W]
      | '#' => #[]
      | _ => connections c
      let d := Dir.ofDelta! (p - (x, y))
      -- if p = (1, 0) then
      -- dbg_trace s!"{(p, repr d, repr outgoing)}"
      let d <- outgoing.find? (· == d)
      return d.flip
    )
  if availableConns.size = 2 then
    -- dbg_trace ("AVAIL", p, repr availableConns)
    let trace := charFromConnections availableConns
    return (map.modify p.2.toNat (·.set! p.1.toNat trace), true)

  let requiredConns := neighboursNSEWIn p w h
    |>.filterMap (fun (x, y) => do
      let c := Char.ofUInt8 map[y.toNat]![x.toNat]!
      let outgoing := match c with
      | '.' => #[]
      | '#' => #[]
      | _ => connections c
      let d := Dir.ofDelta! (p - (x, y))
      -- if p = (1, 0) then
      --   dbg_trace s!"{(p, repr d, repr outgoing)}"
      let d <- outgoing.find? (· == d)
      return d.flip
    )
  if requiredConns.size = 2 then
    -- dbg_trace ("REQ", p, repr requiredConns)
    let trace := charFromConnections requiredConns
    return (map.modify p.2.toNat (·.set! p.1.toNat trace), true)

  return (map, changed)

def timeChar (c : Char) : Nat :=
  match c with
  | '.' => 0
  | '#' => 0
  | '|' => 2
  | '-' => 3
  | 'F' => 5
  | '7' => 7
  | 'L' => 11
  | 'J' => 13
  | _ => panic s!"unknown trace {c}"

def timeBoard (board : Array ByteArray) (w h : Nat) : Nat :=
  (0...w).toList.flatMap (fun x =>
    (0...h).toList.map (fun y => (y + 1 + 1000 * x) * timeChar (Char.ofUInt8 board[y]![x]!))
  ) |>.sum

def main (args : List String) : IO Unit := do
  let lines <- readInputLinesB args[0]!
  let mut lines := lines.filter (·.size > 0)
  let h := lines.size
  let w := lines[0]!.size

  -- let mut available : Array (Array UInt8) := .replicate h (.replicate w 0)
  -- for x in [0:w] do
  --   for y in [0:h] do
  --     available := available.modify y (·.set! x (countAvailable (x, y) lines w h))

  -- IO.println available

  let mut changed := true
  while changed do
    changed := false
    for x in [0:w] do
      for y in [0:h] do
        -- dbg_trace (x, y)
        (lines, changed) := fillTrace (x, y) lines w h changed
    -- IO.println lines
  -- IO.println lines
  IO.println (timeBoard lines w h)

-- #eval main ["samples/09.txt"]
