import Aoc2026.Common.Input
import Std.Data.HashSet
import Std.Data.HashMap
import Std.Data.ByteSlice

open Std (HashMap)
open Std (HashSet)

-- -- :(
-- def ByteArray.reverse (bs : ByteArray) : ByteArray := Id.run do
--   let mut out := ByteArray.emptyWithCapacity bs.size
--   for i in [0:bs.size] do
--     out := out.push bs[bs.size - 1 - i]!
--   return out
--
-- def expand (s : ByteArray) (n : Nat) : ByteArray :=
--   let piece := s[n-1...2*n-1].toByteArray
--   s ++ piece.reverse

def triangle (n : Nat) : Nat :=
  n*(n+1)/2

def inverse_triangle (n : Nat) : Nat :=
  (Nat.sqrt (1 + 8*n) - 1) / 2

partial def getChar (s : ByteArray) (n : Nat) : Char :=
  let len := s.size
  if h : n < len then
    .ofUInt8 s[n]
  else
    let source_round := inverse_triangle (n - len)
    let num_in_round := n - len - triangle (source_round)
    -- dbg_trace s!"{n}: round {source_round} num {num_in_round}"
    let source := source_round + source_round - num_in_round
    -- dbg_trace s!"   {source}"
    getChar s source

def main (args : List String) : IO Unit := do
  let lines <- readInputLines args[0]!
  let seed := lines[0]!.drop 6 |>.toString.toByteArray
  let start := (lines[1]!.drop 16 |>.toNat!) - 1
  let len := lines[2]!.drop 17 |>.toNat!

--   let mut foo := seed
--   let mut n := 1
--   while foo.size < start + len do
--     foo := expand foo n
--     n := n + 1
--
--   IO.println (String.fromUTF8! foo[start...start+len].toByteArray)

  IO.println ((start...start+len).iter.map (getChar seed) |>.toList |> String.ofList)
  IO.println ((start+100000000000000...start+100000000000000+len).iter.map (getChar seed) |>.toList |> String.ofList)
