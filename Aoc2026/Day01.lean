import Std.Data.HashMap
import Aoc2026.Common.Input

open Std (HashMap)

/--
    Product of a list
    QUESTION: how would I namespace this to the List type (like .sum is)
-/
def prod [Mul α] [One α] (l : List α) : α :=
    l.foldl (fun p n => p * n) 1

def main (args : List String) : IO Unit := do
    let input <- readInputLines args[0]!
    -- Blank line will get mapped to none and filtered out
    let parsed := input.filterMap (·.toNat?)
    -- Construct map of ID -> counts
    let counts : HashMap Nat Nat := parsed.foldl (
        fun counts id => counts.alter id (
            -- Counting logic
            fun count? => match count? with
            | none => some 1
            | some n => some (n + 1)
        )
    ) (Std.HashMap.emptyWithCapacity 2000)
    -- Sort by count (second element) and drop ID (first)
    let countList := counts.toList.mergeSort (·.2 ≥ ·.2)
        |> (·.map (·.1))
    let topThree := prod (countList.take 3)
    -- OPTIMISATION: it may be expensive to reverse the list here
    let botThree := prod (countList.reverse.take 3)

    IO.println topThree
    IO.println botThree
