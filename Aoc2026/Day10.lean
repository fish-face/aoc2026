import Aoc2026.Common.Input
import Aoc2026.Common.Grid
import Aoc2026.Common.Vector
import Std.Data.HashSet.Basic
import Std.Data.HashMap
import Batteries.Data.BinaryHeap

open List
open ByteArray

open Std (HashSet)
open Std (HashMap)
open Std (Queue)

open Batteries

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
  goals : Array Pos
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

partial def bfs (r : Region) (robotId : Nat) : Best :=
  let rec doIt
      (r : Region)
      (robotId : Nat)
      (queue : Q)
      (best : Best)
      : Best :=
    match queue.dequeue? with
    | none => best
    | some ((p, score), queue) =>
      if best[p]?.any (· ≤ score) then
        doIt r robotId queue best
      else Id.run do
        let best := best.insert p score
        let robotNeighbours := neighboursIn p r.map.w r.map.h
          |>.filterMap (fun q => if r.map[q]! != WALL then some q else none)
          |>.toList
        let queue' := queue.enqueueAll (robotNeighbours.map (fun q => (q, score + 1)))
        return doIt r robotId queue' best
  doIt r robotId (.empty |> .enqueue (r.goals[robotId]!, 0)) (.emptyWithCapacity 100)

variable {α : Type u} [BEq α] [Hashable α]

structure BucketQueue (α : Type u) [BEq α] [Hashable α] where
  data : Array (List α)
  min : Nat
  max : Nat
  deriving Repr, Inhabited

instance : Singleton (α × Nat) (BucketQueue α) where
  singleton (x : α × Nat) : BucketQueue α :=
    let (x, n) := x
    let arr : Array (List α) := .replicate (n+1) []
    {
      data := arr.set! n [x]
      min := n
      max := n
    }

def BucketQueue.insert (self : BucketQueue α) (x : α) (n : Nat) : BucketQueue α :=
  let data := if self.data.size > n then
    self.data
  else
    self.data ++ Array.replicate (n + 1 - self.data.size) []
  {
    data := data.modify n (fun xs => x :: xs)
    min := Nat.min self.min n
    max := Nat.max self.max n
  }

def BucketQueue.pop? (self : BucketQueue α) : Option (α × Nat × BucketQueue α) := do
  let some n := (self.min...=self.max).iter.find? (fun n =>
    (self.data[n]?).any (fun xs => !xs.isEmpty)) | none

  let x :: xs := self.data[n]! | none
  return (x, n, { self with data := self.data.set! n xs, min := n })

partial def bfs2 (r : Region) (distMap : Best) : Nat :=
  let rec doIt
      (r : Region)
      (queue : BucketQueue (Robots × Nat))
      (best : HashMap Robots Nat)
      : Nat :=
    match queue.pop? with
    | none => 0
    | some ((robots, score), _, queue) =>
      if {r with robots := robots}.allInShelter then
        score
      else if best.getD robots (score + 1) ≤ score then
        doIt r queue best
      else
        let best := best.insert robots score
        let nextRobots := (DirSet.iter NSEW).map (fun (d : Dir) =>
          robots.map (fun p => let q := p + d.toDelta
            -- we rely on the fact that the map is surrounded by walls, so don't need any bounds check
            -- if a robot hits a will it stays put
            if r.map[q]! == WALL then p
            else q
          )
        )
        Id.run do
        let mut queue' := queue
        for nextr in nextRobots do
          let nextscore := score + 1
          -- The estimate we use is the maximum of the part1 distances.
          -- We're very implicitly using the separated structure of the input:
          -- the distances are to the goal *in that sub-region*.
          let nextest := nextr.map (fun q => distMap[q]!)
            |>.foldl max 0
          if nextscore < best[nextr]?.getD (nextscore + 1) then
            queue' := queue'.insert (nextr, nextscore) (nextscore + nextest)

        doIt r queue' best
  doIt r {((r.robots, 0), 0)} (.emptyWithCapacity 100000)

def parseRegion (regionStr : String) : Option Region := do
  let lines := regionStr.splitOn "\n"
    |>.filter (not ·.isEmpty)
  guard (not lines.isEmpty)
  let map : Grid Char := {data := lines.map (·.toList.toArray) |>.toArray, w := lines.head!.length, h := lines.length}
  some {
    map := map.map Elem.fromChar
    goals := map
      |>.iterWithIdx
      |>.filterMap (fun (p, c) => if c = 'S' then some p else none)
      |>.toArray
    robots := map
      |>.iterWithIdx
      |>.filterMap (fun (p, c) => if c = '@' then some p else none)
      |>.toArray
  }

def main (args : List String) : IO Unit := do
  let regions := (<- readInput args[0]!)
    |>.splitOn "\n\n"
    |>.filterMap parseRegion

  -- first get the distance maps for each subregion
  let distMaps := regions.map (fun r =>
    (0...r.robots.size).toList.map (bfs r ·)
  )
  -- Use those to compute part1
  let scores := regions.zip distMaps
    |>.map (fun (r, regionMaps) =>
      let ids := (0...r.robots.size).toList
      let combined := ids.zip regionMaps
      combined.map (fun (id, best) => best[r.robots[id]!]!)
    )
  let score := scores
    |> List.map List.sum
    |> List.prod
  IO.println score

  -- Then use them to help compute part2
  let scores := regions
    |>.zip distMaps
    -- union all the distance maps together; they were calculated on the sub-regions
    -- which don't overlap, so unioning them makes sense
    |>.map (fun (r, maps) => bfs2 r (maps.foldl (· ∪ ·) ∅))
  IO.println (prod scores)
