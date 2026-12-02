import Std.Data.HashMap
import Aoc2026.Common.Input

def part1 (instructions : List Int) : Int :=
  let pos := instructions.foldl (
      fun pos next =>
        let distance := (next - pos) % 6
        let distance := if distance = 0 then
          6
        else
          distance
        pos + distance
    ) 0
  pos

def part2 (instructions : List Int) : Int := Id.run do
  -- All of part2 is about instructions counts, so count 'em
  -- At the task level, we would be rearranging the instructions in
  -- order, so it would come out as blocks of repeated instructions
  let counts := instructions.foldl (
    fun counts instr => counts.modify instr.toNat (· + 1)
  ) #[0, 0, 0, 0, 0, 0]

  -- Calculate distance based on counts:

  let mut dist : Int := 0
  let mut prev := 6
  for i in [0, 5, 4, 3, 2, 1] do
    let count := counts[i]!
    if count = 0 then
      continue
    -- Base distance is 6 per instruction in a block, but the first one of each
    -- block differs based on what the previous block was
    let diff : Int := i - prev + 6
    dist := dist + diff + 6 * (count - 1)
    -- Update the previous instruction - *after* skipping instructions that
    -- didn't appear at all
    prev := i

  pure dist

def main (args : List String) : IO Unit := do
  let input <- readInput args[0]!
  let instructions : (List Int) := input.toList.filterMap (match · with
    | 'r' => some 0
    | 'o' => some 1
    | 'y' => some 2
    | 'g' => some 3
    | 'b' => some 4
    | 'v' => some 5
    | _ => none
  )

  IO.println (part1 instructions)
  IO.println (part2 instructions)
