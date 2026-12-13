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
abbrev G {State} := State → List State

partial def bfsG [BEq State] [Hashable State] (g : State → List State) (start : State) (finished : State → Bool) : Nat :=
  let rec doIt
      (g : State → List State)
      (queue : Queue (State × Nat))
      (best : HashMap State Nat)
      : Queue (State × Nat) × HashMap State Nat × Nat :=
    match queue.dequeue? with
    | none => (queue, best, 0)
    | some ((state, score), queue) =>
      -- dbg_trace {r with robots := r.robots.set! robotId p}
      if finished state then
        (queue, best, score)
      else
        if best[state]?.all (score < ·) then
          let best := best.insert state score
          let neighbours := g state
          let queue' := queue.enqueueAll (neighbours.map (fun q => (q, score + 1)))
          doIt g queue' best
        else
          doIt g queue best
  let (_, _, score) := doIt g (.empty |> .enqueue (start, 0)) (.emptyWithCapacity 100)
  score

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
      -- dbg_trace {r with robots := r.robots.set! robotId p}
      if r.map[p]! == GOAL then
        (queue, best, score)
      else
        if best[p]?.all (score < ·) then
          let best := best.insert p score
          let robotNeighbours := neighboursIn p r.map.w r.map.h
            |>.filterMap (fun q => if r.map[q]! != WALL then some q else none)
            |>.toList
          let queue' := queue.enqueueAll (robotNeighbours.map (fun q => (q, score + 1)))
          doIt r robotId queue' best
        else
          doIt r robotId queue best
  let (_, _, score) := doIt r robotId (.empty |> .enqueue (r.robots[robotId]!, 0)) (.emptyWithCapacity 100)
  score

def estimate (r : Region) (robots : Robots) : Nat :=
  -- We are (ab)using here the fact that the robot and goal order matches up
  let distances := robots.zip r.goals
    |>.map (fun (pr, pg) =>
      let delta := pg - pr
      (Int.natAbs delta.1) + (Int.natAbs delta.2)
    )
  Array.foldl max 0 distances

instance : Ord (Robots × Nat × Nat) where
  compare := (fun (_, score_a, estimate_a) (_, score_b, estimate_b) => compare (score_b + estimate_b) (score_a + estimate_a))

abbrev Q2 := BinaryHeap (Robots × Nat × Nat)
abbrev Best2 := HashMap Robots Nat

partial def bfs2 (r : Region) : Nat :=
  let rec doIt
      (r : Region)
      (queue : Q2)
      (best : Best2)
      : Nat :=
    match queue.extractMax with
    | (none, _) => 0
    | (some (robots, (score, _estimate)), queue) =>
      -- dbg_trace {r with robots := r.robots.set! robotId p}
      if {r with robots := robots}.allInShelter then
        -- dbg_trace s!"found at {path}"
        score
      else
        -- if best[robots]?.all (score < ·) then
          -- dbg_trace (score, _estimate)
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
            let nextest := estimate r nextr
            if nextscore < best[nextr]?.getD (nextscore + 1) then
              queue' := queue'.insert (nextr, nextscore, nextest)
          -- let queue' := queue.enqueueAll (nextRobots.map (fun rs => (rs, score + 1)))
          -- let queue' := nextRobots.fold (fun q p => q.insert (p, score + 1, estimate r p)) queue
          doIt r queue' best
        -- else
          -- doIt r queue best
  doIt r (.singleton (r.robots, 0, estimate r r.robots)) (.emptyWithCapacity 100)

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

  -- let scores := regions.map (fun r =>
    -- (0...r.robots.size).toList.map (bfs r ·)
  -- )
  let scores := regions.map (fun r =>
    (0...r.robots.size).toList.map (fun robotId => bfsG
      (fun (r, robotId, p) =>
          neighboursIn p r.map.w r.map.h
            |>.filterMap (fun q => if r.map[q]! != WALL then some q else none)
            |>.toList
            |>.map (fun q => (r, robotId, q))
      )
      (r, robotId, r.robots[robotId]!)
      (fun (r, _, p) => r.map[p]! == GOAL)
    )
  )
  let score := scores
    |>.map sum
    |>.prod
  IO.println score

  let scores := regions.map bfs2
  -- let scores := regions.map (fun r =>
    -- bfsG
      -- (fun (r, robots) =>
        -- (DirSet.iter NSEW).map (fun (d : Dir) =>
          -- robots.map (fun p => let q := p + d.toDelta
            -- -- we rely on the fact that the map is surrounded by walls, so don't need any bounds check
            -- -- if a robot hits a will it stays put
            -- if r.map[q]! == WALL then p
            -- else q
          -- )
        -- )
          -- |>.toList
          -- |>.map fun robots => (r, robots)
      -- )
      -- (r, r.robots)
      -- fun (r, robots) => {r with robots := robots}.allInShelter
  -- )
  IO.println (prod scores)
