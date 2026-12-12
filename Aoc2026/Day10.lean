import Aoc2026.Common.Input
import Aoc2026.Common.Grid
import Std.Data.HashSet.Basic
import Std.Data.HashMap

open List
open ByteArray

open Std (HashSet)
open Std (HashMap)
open Std (Queue)

inductive Elem where
  | WALL : Elem
  | PATH : Elem
  | GOAL : Elem
  deriving Inhabited, BEq, Hashable

open Elem

instance : ToString Elem where
  toString
  | .WALL => "#"
  | .PATH => "."
  | .GOAL => "S"

def Elem.fromChar (c : Char) : Elem :=
  match c with
  | '@' => PATH
  | '.' => PATH
  | '#' => WALL
  | 'S' => GOAL
  | _ => panic s!"unknown element {c}"

abbrev Robots := Array Pos

structure Region where
  map : Grid Elem
  robots : Robots
  deriving BEq, Hashable, Inhabited

instance : ToString Region where
  toString
  | self =>
    let grid : Grid Char := self.map.map (fun e => String.front (toString e))
    toString (self.robots.foldl (fun g p => Grid.set g p '@') grid)

def Region.allInShelter (self : Region) : Bool :=
  self.robots.all (self.map[·]! == GOAL)

abbrev Q := Queue (Pos × Nat)
abbrev Best := HashMap Pos Nat

partial def bfs (r : Region) (robotId : Nat) : Nat :=
  let rec doIt
      (r : Region)
      (robotId : Nat)
      (queue : Q)
      (best : Best)
      : Q × Best × Nat :=
    match queue.dequeue? with
    | none => (queue, best, 0)
    | some ((p, score), queue) =>
      -- let node := path.head!
      -- dbg_trace {r with robots := r.robots.set! robotId p}
      -- let path := node :: path
      if r.map[p]! == GOAL then
        -- dbg_trace s!"found at {path}"
        (queue, best, score)
      else
        if best[p]?.all (score < ·) then
          let best := best.insert p score
          /- #[ #[the positions the i'th robot can validly move to ] ] -/
          -- let robotNeighbours := robots
            -- |>.zipIdx
            -- |>.filterMap (fun (p, i) =>
              -- if r.map[p]! == GOAL then none else some (neighboursIn p r.map.w r.map.h |>.filterMap (fun q => if r.map[q]! != WALL then some (i, q) else none))
            -- )
            -- |>.flatten
            -- |>.toList
          let robotNeighbours := neighboursIn p r.map.w r.map.h
            |>.filterMap (fun q => if r.map[q]! != WALL then some q else none)
            |>.toList
          let queue' := queue.enqueueAll (robotNeighbours.map (fun q => (q, score + 1)))
          doIt r robotId queue' best
        else
          doIt r robotId queue best
  let (_, _, score) := doIt r robotId (.empty |> .enqueue (r.robots[robotId]!, 0)) (.emptyWithCapacity 100)
  score

def parseRegion (regionStr : String) : Option Region := do
  let lines := regionStr.splitOn "\n"
    |>.filter (not ·.isEmpty)
  guard (not lines.isEmpty)
  let map : Grid Char := {data := lines.map (·.toList.toArray) |>.toArray, w := lines.head!.length, h := lines.length}
  some {
    map := map.map Elem.fromChar
    robots := map
      |>.iterWithIdx
      |>.filterMap (fun (p, c) => if c = '@' then some p else none)
      |>.toArray
  }

def main (args : List String) : IO Unit := do
  let regions := (<- readInput args[0]!)
    |>.splitOn "\n\n"
    |>.filterMap parseRegion

  let scores := regions.map (fun r =>
    (0...r.robots.size).toList.map (bfs r ·)
  )
  let score := scores
    |>.map sum
    |>.prod
  IO.println score
