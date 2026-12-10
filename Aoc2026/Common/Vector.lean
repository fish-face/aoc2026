abbrev Pos := Int × Int

instance : Add Pos where
  add
    | (x, y), (dx, dy) => (x + dx, y + dy)

instance : Sub Pos where
  sub
    | (x1, y1), (x2, y2) => (x1 - x2, y1 - y2)

instance : HMul Int Pos Pos where
  hMul
    | c, (x, y) => (c*x, c*y)

def neighbours (p : Pos) : Array Pos :=
  #[
    (0, 1),
    (1, 0),
    (0, -1),
    (-1, 0),
  ].map (p + ·)

def neighboursIn (p : Pos) (w h : Nat) :=
  neighbours p
    |> Array.filter (fun (x, y) => (x ≥ 0 ∧ y ≥ 0 ∧ x.toNat < w ∧ y.toNat < h))

def neighboursNSEW (p : Pos) : Array Pos :=
  #[
    (0, 1),
    (0, -1),
    (1, 0),
    (-1, 0),
  ].map (p + ·)

def neighboursNSEWIn (p : Pos) (w h : Nat) :=
  neighboursNSEW p
    |> Array.filter (fun (x, y) => (x ≥ 0 ∧ y ≥ 0 ∧ x.toNat < w ∧ y.toNat < h))

inductive Dir : Type where
  | N : Dir
  | E : Dir
  | S : Dir
  | W : Dir
  deriving Inhabited, Repr, BEq

def Dir.ofDelta? (p : Pos) : Option Dir := do
  match p with
  | (0, 1) => return S
  | (1, 0) => return E
  | (0, -1) => return N
  | (-1, 0) => return W
  | _ => none

def Dir.ofDelta! (p : Pos) : Dir :=
  match p with
  | (0, 1) => S
  | (1, 0) => E
  | (0, -1) => N
  | (-1, 0) => W
  | _ => panic s!"{p} is not a valid cardinal direction"

def Dir.toDelta (d : Dir) : Pos :=
  match d with
  | S => (0, 1)
  | E => (1, 0)
  | N => (0, -1)
  | W => (-1, 0)

def Dir.flip (d : Dir) : Dir :=
  match d with
  | S => N
  | E => W
  | N => S
  | W => E

abbrev Dirs := Vector Bool 4

def Dir.toFin : Dir → Fin 4
  | N => 0
  | E => 1
  | S => 2
  | W => 3

instance : GetElem Dirs Dir Bool (fun _ _ => True) where
  getElem xs d _ := xs.get d.toFin
