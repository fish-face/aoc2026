import Aoc2026.Common.Input

open List

instance : GetElem String Nat Char
    (fun s i => i < s.toUTF8.size) where
  getElem s i _ := String.Pos.Raw.get! s ⟨i⟩

def main (args : List String) : IO Unit := do
  let input <- readInput args[0]!
  let size := (input.toList.findIdx? (· = '\n')).get!
  let lines := toArray (input.splitOn "\n")
  let mut part1 := 0
  let mut part2 := 0

  for (line_a, y) in lines.zipIdx do
    let mut trees : List Nat := []
    for (c_a, x_a) in (String.toList line_a).zipIdx do
      if c_a = '#' then
        for x_b in trees do
          let side := x_a - x_b
          if y + side ≥ size then continue
          if lines[y + side]![x_b]! = '#' && lines[y + side]![x_a]! = '#' then
            part1 := part1 + 1
        trees := x_a :: trees
        for y_b in [y+1:size] do
          let y_off := y_b - y
          let line_b := lines[y_b]!
          for (c_a, x_b) in (String.toList line_b).zipIdx do
            if x_b ≤ x_a then continue
            if c_a = '#' then
              let x_off := x_b - x_a
              -- dbg_trace s!"{y} {x_a}, {y_b} {x_b}; {x_off} {y_off} --> {y + x_off + y_off} {x_a + x_off - y_off}, {y + x_off} {x_a - y_off}"
              if y_off > x_a then continue
              if x_a + x_off - y_off ≥ size then continue
              if (x_a : Int) + x_off - y_off < 0 then continue
              if y + x_off + y_off ≥ size then continue
              if lines[y + x_off + y_off]![x_a + x_off - y_off]! = '#' &&
                 lines[y + x_off]![x_a - y_off]! = '#' then
                -- dbg_trace "  yes"
                part2 := part2 + 1
              -- else
              --   dbg_trace "  no"

  IO.println part1
  IO.println (part1 + part2)
