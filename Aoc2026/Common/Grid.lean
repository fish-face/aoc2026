import Aoc2026.Common.Vector

abbrev Grid α := Array (Array α)

instance : GetElem (Grid α) Pos α
  (fun g (x, y) =>
    if hy : 0 ≤ y ∧ y < (g.size : Int) then
      0 ≤ x ∧ x < (g[y.toNat]'(by omega)).size
    else
      False
  ) where
  getElem
    | g, (x, y), h => by
      dsimp only at h
      split at h
      · exact (g[y.toNat]'(by omega))[x.toNat]'(by omega)
      · exact h.elim

def Grid.set (g : Grid α) (p : Pos) (v : α) : Grid α :=
  g.modify p.2.toNat (·.set! p.1.toNat v)

def Grid.modify (g : Grid α) (p : Pos) (f : α → α) : Grid α :=
  Array.modify g p.2.toNat (Array.modify · p.1.toNat f)

instance : ToString (Array ByteArray) where
  toString
  | self => self.map (·.toList.map Char.ofUInt8 |> String.ofList)
      |>.toList
      |> String.intercalate "\n"
