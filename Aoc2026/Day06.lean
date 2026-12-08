
import Aoc2026.Common.Input
import Std.Data.HashSet.Basic
import Std.Data.HashMap

open List
open ByteArray

open Std (HashSet)
open Std (HashMap)
open Std (Queue)

abbrev Graph := HashMap Nat (List Nat)
abbrev Q := Queue (List Nat)
abbrev Seen := HashSet Nat
abbrev Best := HashMap Nat Nat

local instance : HAdd (Nat × Nat) (Int × Int) (Nat × Nat) where
  hAdd
    | (x, y), (dx, dy) => (((x : Int) + dx).toNat, ((y : Int) + dy).toNat)

partial def bfs (g : Graph) (start goal : Nat) : List Nat :=
  let rec doIt
      (g : Graph)
      (queue : Q)
      -- (seen : Seen)
      (best : Best)
      -- (path : List Nat)
      -- : Q × Seen × Best × List Nat :=
      : Q × Best × List Nat :=
    match queue.dequeue? with
    | none => (queue, best, [])
    | some (path, queue) =>
      let node := path.head!
      dbg_trace s!"{node}"
      -- let path := node :: path
      if node = goal then
        dbg_trace s!"found at {path}"
        (queue, best, path)
      else
        if best[node]?.all (path.length < ·) then
          let best := best.insert node path.length
          let queue' := queue.enqueueAll (g.getD node [] |>.map (· :: path))
          dbg_trace s!"    {queue'.toArray}"
          doIt g queue' best
        else
          doIt g queue best
  let (_, _, p) := doIt g (.empty |> .enqueue [start]) (.emptyWithCapacity 100)
  p

def test : Graph :=
  let g : Graph := .emptyWithCapacity 10
  let g := g.insertMany [(0, [1]), (1, [2]), (2, [3, 4]), (3, [5])]
  g

def parseLine (line : String) : Option (Nat × List Nat) := do
  let elems := line.splitOn "-"
  let node <- elems[0]?
  let node <- node.toNat?
  let edges := (<- elems[1]?).splitOn "," |>.map String.toNat!
  return (node, edges)

def main (args : List String) : IO Unit := do
  let lines <- parseInputLines args[0]! parseLine

  -- Build graph
  let mut g : Graph := .emptyWithCapacity 100
  for (v, es') in lines do
    g := g.alter v (fun es => some (es.getD [] ++ es'))
    for w in es' do
      g := g.alter w (fun es => some (v :: es.getD []))

-- This part 1 is unnecessary put elegant!

--   -- Part 1: Flood fill from outermost layer
--   let mut layer := HashSet.ofList (
--     g.toList
--       |>.filter (fun (_, es) => es.length = 2 || es.length = 3)
--       |>.map (·.1)
--     )
--
--   let mut seen := layer
--
--   while layer.size > 1 do
--     layer := .ofList (layer
--       |>.toList
--       |>.flatMap (fun v => g[v]!.filter (fun w => w ∉ seen))
--     )
--
--     seen := seen ∪ layer
--
--   IO.println (layer.toList)

  -- Part 2.A: Start by placing the graph in *a* grid configuration

  -- Part 2.A.i: Place the outermost layer in a rectangle

  let origin := g.toList
    |>.filter (fun (_, es) => es.length = 2)
    |>.head!
    |>.fst
  let mut v := origin
  let mut p := (0, 0)
  let mut dp : (Int × Int) := (0, 1)
  let mut map := HashMap.ofList [(v, p)]
  let mut usedCoords := HashMap.emptyWithCapacity 1600
  usedCoords := usedCoords.insert p v

  v := g[v]!.head!
  p := p + dp
  map := map.insert v p
  usedCoords := usedCoords.insert p v

  let isValidNextNode {α} (map : HashMap Nat α) (w v : Nat) : Bool :=
    v ∉ map ∧ (g[v]!.filter (· ≠ w)).length ∈ [1,2]

  -- Go around the outermost edge, assigning coordinates as we go.
  -- we can tell we're on the edge because edge nodes have 3 or 2 edges.
  -- we can tell when to turn a corner because corner nodes have 2.
  while true do
    -- IO.println s!"{p}: {v}"
    let es := g[v]!.filter (isValidNextNode map v)
    if es.length != 1 then
    --   IO.println es
      break
    v := es.head!
    p := p + dp
    map := map.insert v p
    usedCoords := usedCoords.insert p v
    if g[v]!.length = 2 then
      dp := match dp with
      | (0, 1) => (1, 0)
      | (1, 0) => (0, -1)
      | (0, -1) => (-1, 0)
      | (-1, 0) => (0, 1)
      | _ => panic! "oops"

  -- Part 2.A.ii: spiral around the inner part of the grid
  while true do
    let es := g[v]!.filter (fun w =>
      w ∉ map ∧
      ¬(g[w]!.filter (fun u =>
        u ≠ v ∧
        u ∈ map ∧
        map[u]!.1 ≠ map[v]!.1 ∧
        map[u]!.2 ≠ map[v]!.2
      )).isEmpty
    )
    -- so elements of es are not in map, *and* have at least one neighbour other than v in the map
    -- which is *diagonal* from v. The diagonality makes later calculations easier (and is always
    -- possible, thankfully)
    if es.length = 0 then
      -- IO.println es
      break
    let next := es.head!
    -- the same inner filter as above, so we know there is one
    let neighbours := g[next]!.filter (fun w =>
      w ≠ v ∧
      w ∈ map ∧
      map[w]!.1 ≠ map[v]!.1 ∧
      map[w]!.2 ≠ map[v]!.2
    )
    -- IO.println s!"v: {v} --> {map[v]!}; next: {next}"
    let neighbour := neighbours.head!
    let p_v := map[v]!
    let p_n := map[neighbour]!

    let p_a := (p_v.1, p_n.2)
    let p_b := (p_n.1, p_v.2)
    let p_next := if p_a ∈ usedCoords then p_b else p_a

    v := next
    map := map.insert v p_next
    usedCoords := usedCoords.insert p_next v

  -- Surprise Part 1! We've laid out the grid completely starting from (0,0), we know
  -- (from inspection) the grid extends to (40,40) so its middle coordinate is at (20,20)
  IO.println usedCoords[(20, 20)]!

  -- Part 2.B: through the magic of Linear Algebra, calculate the transformation that puts the
  --  grid in the right place

  let (x1, y1) := Prod.map Int.ofNat Int.ofNat map[1]!
  let (x2, y2) := Prod.map Int.ofNat Int.ofNat map[2]!
  let (x3, y3) := Prod.map Int.ofNat Int.ofNat map[3]!
  let out := 2026

  let a := (9 *(3 *y1 - y2 - 2 *y3))/(x1 *(y2 - y3) + x2 *(y3 - y1) + x3 *(y1 - y2))
  let b := (9 *(-3 *x1 + x2 + 2 *x3))/(x1 *(y2 - y3) + x2 *(y3 - y1) + x3 *(y1 - y2))
  let c := (-56 *x1 *y2 + 29 * x1 * y3 + 56 *x2 *y1 - 47 *x2 *y3 - 29 *x3 *y1 + 47 *x3 *y2)/(-x1 *y2 + x1 *y3 + x2 *y1 - x2 *y3 - x3 *y1 + x3 *y2)
  let d := (24 *y1 + 5 *y2 - 29 * y3)/(-x1 * y2 + x1 * y3 + x2 * y1 - x2 * y3 - x3 * y1 + x3 * y2)
  let e := (24 * x1 + 5 * x2 - 29 * x3)/(x1 * (y2 - y3) + x2 * (y3 - y1) + x3 * (y1 - y2))
  let f := (-35 * x1 * y2 + 59 * x1 * y3 + 35 * x2 * y1 - 30 * x2 * y3 - 59 * x3 * y1 + 30 * x3 * y2)/(-x1 * y2 + x1 * y3 + x2 * y1 - x2 * y3 - x3 * y1 + x3 * y2)

  let f (p : Nat × Nat) : Int × Int :=
    let (x, y) := p
    (a * x + b * y + c, d * x + e * y + f)

  -- finally apply the transformation

  let part2 := f map[out]!
  IO.println s!"{part2.1},{part2.2}"
