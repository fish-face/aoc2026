import Aoc2026.Common.Vector

-- abbrev Grid α := Array (Array α)
structure Grid α where
  data : Array (Array α)
  w : Nat
  h : Nat
  deriving Inhabited, Repr, BEq, Hashable

instance : GetElem (Grid α) Pos α
  (fun g (x, y) =>
    if hy : 0 ≤ y ∧ y < (g.data.size : Int) then
      0 ≤ x ∧ x < (g.data[y.toNat]'(by omega)).size
    else
      False
  ) where
  getElem
    | g, (x, y), h => by
      dsimp only at h
      split at h
      · exact (g.data[y.toNat]'(by omega))[x.toNat]'(by omega)
      · exact h.elim

instance : ToString (Grid Char) where
  toString
  | self => self.data.map (fun row =>
        row
          |> .map toString
          |> Array.toList
          |> String.join)
      |>.toList
      |> String.intercalate "\n"

instance [ToString α] : ToString (Grid α) where
  toString
  | self => self.data.map (fun row =>
        row
          |> .map toString
          |> Array.toList
          |> String.intercalate " ")
      |>.toList
      |> String.intercalate "\n"

def Grid.set (g : Grid α) (p : Pos) (v : α) : Grid α :=
  {g with data := g.data.modify p.2.toNat (·.set! p.1.toNat v)}

def Grid.modify (g : Grid α) (p : Pos) (f : α → α) : Grid α :=
  {g with data := Array.modify g.data p.2.toNat (Array.modify · p.1.toNat f)}

def Grid.iterIdx (self : Grid α) :=
  (0...Int.ofNat self.w).iter.flatMap fun x =>
    (Std.Iter.repeat id x).zip (0...Int.ofNat self.h).iter

def Grid.iter [Inhabited α] (self : Grid α) :=
  self.iterIdx.map (self[·]!)

def Grid.iterWithIdx [Inhabited α] (self : Grid α) :=
  self.iterIdx.map (fun p => (p, self[p]!))

def Grid.map (self : Grid α) (f : α → β) :=
  {self with data := self.data.map (Array.map f ·)}

instance : ToString (Array ByteArray) where
  toString
  | self => self.map (·.toList.map Char.ofUInt8 |> String.ofList)
      |>.toList
      |> String.intercalate "\n"
