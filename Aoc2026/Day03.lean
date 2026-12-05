import Aoc2026.Common.Input

open List

instance : GetElem String Nat Char
    (fun s i => i < s.toUTF8.size) where
  getElem s i _ := String.Pos.Raw.get! s ⟨i⟩

def main (args : List String) : IO Unit := do
  let input <- readInputLinesB args[0]!
  let size := input.size - 1
  -- let lines := toArray (input.splitOn "\n")
  let mut part1 := 0
  let mut part2 := 0

  for (line_a, y_a) in (input.toList).zipIdx do
    for (c_a, x_a) in (line_a.toList).zipIdx do
      if c_a = '#'.toUInt8 then
        for x_b in [x_a+1 : size] do
          let c_b := line_a[x_b]!
          let side := x_b - x_a
          if c_b = '#'.toUInt8 then
            -- dbg_trace s!"A {x_a},{y_a}: {side}"
            if y_a + side < size &&
              input[y_a + side]![x_b]! = '#'.toUInt8 &&
              input[y_a + side]![x_a]! = '#'.toUInt8 then
                -- dbg_trace "  yes"
                part1 := part1 + 1
               -- else
                -- dbg_trace "  no"

          for y_b in [y_a+1:size] do
            let y_off := y_b - y_a
            let c_b := input[y_b]![x_b]!
            if c_b != '#'.toUInt8 then
              continue

            let x_off := side
            -- dbg_trace s!"{y_a} {x_a}, {y_b} {x_b}; {x_off} {y_off} --> {y_a + x_off + y_off} {x_a + x_off - y_off}, {y_a + x_off} {x_a - y_off}"
            if y_off > x_a then continue
            if x_a + x_off - y_off ≥ size then continue
            if (x_a : Int) + x_off - y_off < 0 then continue
            if y_a + x_off + y_off ≥ size then continue
            if input[y_a + x_off + y_off]![x_a + x_off - y_off]! = '#'.toUInt8 &&
               input[y_a + x_off]![x_a - y_off]! = '#'.toUInt8 then
              -- dbg_trace "  yes"
              part2 := part2 + 1
            -- else
            --   dbg_trace "  no"

  IO.println part1
  IO.println (part1 + part2)

-- #eval main ["samples/03.txt"]
