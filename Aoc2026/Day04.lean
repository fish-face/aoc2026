import Aoc2026.Common.Input

open List

def valid
  (line : ByteArray)
  (len r : Nat)
  (h : r > 0) : Bool := Id.run do
  -- A repeat is valid if you can start at index 0 and see the same character at 0+r, 0+2r, 0+3r etc
  -- and then start at 1 and see the same at 1+r, 1+2r, 1+3r, etc, all the way up to index r-1.
  -- ("The same" ignores ?s of course)
  for i in [0:r] do
    -- Find the first non-? at this r
    let mut i := i
    let mut c := 0
    while i < len && line[i]! = '?'.toUInt8 do
      i := i + r
    if i ≥ len then
      -- There was none, so this r imposes no restrictions
      continue
    else
      c := line[i]!

    for j in ({
      start := i,
      stop := len,
      step := r,
      -- Proof that step is positive!!
      step_pos := h
    } : Std.Legacy.Range) do
      if line[j]! ≠ '?'.toUInt8 && line[j]! ≠ c then
        -- No match, so this r doesn't work.
        return false
  return true

def process_line (line : ByteArray) : Nat :=
  let len := line.size

  Id.run do
  -- Loop through repeat-lengths and construct the repeating blueprint on the go
  for h : repeat_len in [1:len+1] do
    if valid line len repeat_len h.lower then
      return repeat_len
  -- We fall through on blank lines
  return 0

def main (args : List String) : IO Unit := do
  let input <- readInputLinesB args[0]!
  IO.println (Array.sum (Array.map process_line input))
  IO.println (process_line (input.foldl (· ++ ·) (ByteArray.emptyWithCapacity 10000)))
