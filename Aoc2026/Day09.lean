import Aoc2026.Common.Input
import Aoc2026.Common.Vector
import Aoc2026.Common.Grid
import Std.Data.HashSet
import Std.Data.HashMap
import Std.Data.ByteSlice

open Std (HashMap)
open Std (HashSet)

open Dir

structure Board where
  connections : (Grid DirSet)
  forbidden : (Grid DirSet)
  w : Nat
  h : Nat
  target : Nat
  deriving Inhabited

def charFromBools (bs : DirSet × DirSet) : Char :=
  let (conns, forbids) := bs
  if conns.count = 2 then
    match conns with
    --   N      E      S      W
    | #v[false, true,  true,  false] => 'F'
    | #v[false, false, true,  true]  => '7'
    | #v[true,  true,  false, false] => 'L'
    | #v[true,  false, false, true]  => 'J'
    | #v[false, true,  false, true]  => '-'
    | #v[true,  false, true,  false] => '|'
    | _ => panic s!"cannot get char for {repr bs}"
  else if forbids = #v[true, true, true, true] then
    '#'
  else if forbids.count = 3 then
    '!'
  else
    '.'

def Board.iter (self : Board) :=
  (0...Int.ofNat self.w).iter.flatMap fun x =>
    (Std.Iter.repeat id x).zip (0...Int.ofNat self.h).iter

def Board.iterFrom (self : Board) (start : Pos) :=
  let row := Std.Iter.append (start.1...Int.ofNat self.w).iter (0...start.1).iter
  let col := Std.Iter.append (start.2...Int.ofNat self.h).iter (0...start.2).iter
  row.flatMap fun x => (Std.Iter.repeat id x).zip col

instance : ToString Board where
  toString
  | self => self.connections.data.zip self.forbidden.data
      |> Array.map (fun (ra, rb) =>
        ra.zip rb
          |> .map charFromBools
          |> Array.toList
          |> String.ofList)
      |>.toList
      |> String.intercalate "\n"

mutual
  partial def connect (board : Board) (p : Pos) (incoming : Dir) : Option Board := do
    if not (p.isIn board.w board.h) then
      return board
    if board.connections[p]![incoming.toFin] then
      return board
    if (board.connections[p]! ∪ incoming.toDirs |>.count) > 2 then
      -- dbg_trace s!"bad"
      -- illegal connection attempt!
      none

    let mut board := {
      board with connections := board.connections.modify p (fun dirs => dirs ∪ incoming.toDirs)
    }

    if board.connections[p]!.count = 2 then
      -- settling a trace doesn't create new outgoing connections, but does create new outgoing forbidden connections
      board <- some {
        board with
          forbidden := board.forbidden.modify p (fun forbids => forbids ∪ board.connections[p]!.map not)
      }
      guard (board.forbidden[p]!.count = 2)
      board <- board.forbidden[p]!.iter.foldM (
        -- dir ranges over the forbidden outgoing connections at p
        fun board dir => disconnect board (p + dir.toDelta) (Dir.flip dir)
      ) board

    return board

  partial def disconnect (board : Board) (p : Pos) (incoming : Dir) : Option Board := do
    if not (p.isIn board.w board.h) then
      return board
    if board.forbidden[p]![incoming.toFin] then
      return board
    if (board.forbidden[p]! ∪ incoming.toDirs |>.count) > 2 then
      -- dbg_trace s!"{p} is illegal: {repr board.connections[p]!} {repr board.forbidden[p]!}"
      -- illegal disconnection attempt!
      none

    let mut board := {
      board with forbidden := board.forbidden.modify p (fun dirs => dirs ∪ incoming.toDirs)
    }

    if board.forbidden[p]!.count = 2 then
      -- this settles the trace
      board <- some {board with connections := board.connections.modify p (fun conns => conns ∪ board.forbidden[p]!.map not)}
      guard (board.connections[p]!.count = 2)
      -- and may also create outgoing connections
      board <- board.connections[p]!.iter.foldM (
        -- dir ranges over the known connections
        fun board dir => connect board (p + dir.toDelta) (Dir.flip dir)
      ) board

    return board

  partial def work (board : Board) (p : Pos) : Option Board := do
    -- if p = (4, 0) then
    -- dbg_trace s!"working {p}: {repr board.connections[p]!} {repr board.forbidden[p]!}"
    if board.forbidden[p]!.count = 2 then
      let board :=
        if board.connections[p]!.count < 2 then
          {
            board with
              connections := board.connections.modify p (· ∪ board.forbidden[p]!.map not)
          }
        else board
      -- The connection/disconnection that caused this call ended up determining the connections at p
      -- Hence there are follow-up connections/disconnections that need to be made
      let board <- board.connections[p]!.iter.foldM (
        fun board dir => connect board (p + dir.toDelta) (Dir.flip dir)
      ) board
      let board <- board.forbidden[p]!.iter.foldM (
        fun board dir => disconnect board (p + dir.toDelta) (Dir.flip dir)
      ) board
      return board
    else
      return board
end

def solve (board : Board) : Option Board := do
  let mut board := board
  for x in (0...Int.ofNat board.w) do
    for y in (0...Int.ofNat board.h) do
      let p := (x, y)
      board <- work board p
  return board

def checkCycle (board : Board) (p : Pos) : Option Nat := do
  let mut acc := 1
  let mut q := p + (← board.connections[p]!.iter.first?)
  -- if p = (1, 1) then
  --   dbg_trace s!"checking cycle at {p}"
  let mut prev := p
  while q ≠ p do
    -- dbg_trace s!"{p} {prev} {q}"
    -- let dirs := board.connections[q]!.iter.toList
    -- dbg_trace repr dirs
    if board.connections[q]!.count ≠ 2 then
      -- if p = (1, 1) then
      --   dbg_trace s!"incomplete at {q}"
      none
    let dir? := board.connections[q]!.iter.find? (q + ·.toDelta ≠ prev)
    if let some dir := dir? then
      acc := acc + 1
      prev := q
      q := q + dir.toDelta
    else
      -- if p = (1, 1) then
      --   dbg_trace s!"wtf at {q}"
      none

  some acc

partial def complete (board : Board) (start : Pos := (0, 0)): Option Board := do
  -- dbg_trace "PROGRESS"
  -- dbg_trace board
  -- if (checkCycle board (0, 0)).isEqSome board.target then
  --   dbg_trace "FOUND"
  for p in board.iterFrom start do
    for trial in DirSet.iter ((board.connections[p]! ∪ board.forbidden[p]!).map not) do
      match connect board p trial
        >>= solve
        with
      | some consistent =>
        let cycleLength? := checkCycle consistent p
        -- dbg_trace s!"cycle: {cycleLength?}"
        if cycleLength? = some consistent.target then
          return consistent
        else if cycleLength?.isSome then
          let forced := disconnect board p trial
          assert! forced.isSome
          if let some result := (forced >>= (complete · p)) then
            return result
          -- else
          --   dbg_trace "KILL BRANCH (A)"
        -- else
        --   dbg_trace s!"consistent at {p}: {repr trial}"
        --   dbg_trace consistent
      | none =>
        let forced := disconnect board p trial
        assert! forced.isSome
        if let some result := (forced >>= (complete · p)) then
          return result
        -- else
        --   dbg_trace "KILL BRANCH (B)"

  none

def connections' (c : Char) : DirSet :=
  match c with
  | 'F' => #v[false, true,  true,  false]
  | '7' => #v[false, false, true,  true]
  | 'L' => #v[true,  true,  false, false]
  | 'J' => #v[true,  false, false, true]
  | '-' => #v[false, true,  false, true]
  | '|' => #v[true,  false, true,  false]
  | '#' => #v[false, false, false, false]
  | '.' => #v[false, false, false, false]
  | _ => panic s!"cannot get connections' of {c}"

def forbids (c : Char) : DirSet :=
  match c with
  | 'F' => #v[true,  false, false, true]
  | '7' => #v[true,  true,  false, false]
  | 'L' => #v[false, false, true,  true]
  | 'J' => #v[false, true,  true,  false]
  | '-' => #v[true,  false, true,  false]
  | '|' => #v[false, true,  false, true]
  | '#' => #v[true,  true,  true,  true]
  | '.' => #v[false, false, false, false]
  | _ => panic s!"cannot get connections' of {c}"

def timeTrace (ds : DirSet) : Nat :=
  match ds with
  | #v[true, false, true, false] => 2
  | #v[false, true, false, true] => 3
  | #v[false, true, true, false] => 5
  | #v[false, false, true, true] => 7
  | #v[true, true, false, false] => 11
  | #v[true, false, false, true] => 13
  | _ => 0

def timeBoard (board : Board) : Nat :=
  (0...board.w).toList.flatMap (fun x =>
    (0...board.h).toList.map (fun y => (y + 1 + 1000 * x) * timeTrace (board.connections[(Int.ofNat x, Int.ofNat y)]!))
  ) |>.sum

def main (args : List String) : IO Unit := do
  let lines <- readInputLinesB args[0]!
  let lines := lines.filter (·.size > 0)
  let h := lines.size
  let w := lines[0]!.size

  let conns : Grid DirSet := {data := lines.map (·.data.map (fun c => connections' (Char.ofUInt8 c))), w := w, h := h}
  let mut forbidden : Grid DirSet := {data := .replicate h (.replicate w #v[false, false, false, false]), w := w, h := h}
  let mut obstacles := 0

  for x in (0...Int.ofNat w) do
    for y in (0...Int.ofNat h) do
      let p := (x, y)
      let forbiddenHere := #v[N, E, S, W]
        |>.map (fun d : Dir => Id.run do
          -- q is the neighbour in direction of d
          let q : Pos := p + d
          -- if p = (4, 0) then
          --   dbg_trace s!"{q} {q.isIn w h}"
          not (q.isIn w h) ||
          (forbids (Char.ofUInt8 lines[p.2.toNat]![p.1.toNat]!))[d.toFin] ||
          (forbids (Char.ofUInt8 lines[q.2.toNat]![q.1.toNat]!))[d.flip.toFin]
        )
      forbidden := forbidden.set p forbiddenHere
      if lines[p.2.toNat]![p.1.toNat]! = '#'.toUInt8 then
        obstacles := obstacles + 1

  let mut board : Board := {
    connections := conns
    forbidden := forbidden
    w := w
    h := h
    target := w * h - obstacles
  }
  -- IO.println board
  board := (solve board).get!
--   IO.println ""
--   IO.println board
--   IO.println ""
--
--   let p : Pos := (5,2)
--   IO.println s!"conns at {p}: {(repr board.connections[p]!)}"
--   IO.println s!"forbids at {p}: {(repr board.forbidden[p]!)}"
  IO.println (timeBoard board)

  -- IO.println board
  board := (complete board).get!
  -- IO.println board
  IO.println (timeBoard board)

-- #eval main ["samples/09.txt"]
