import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Mathlib.Analysis.Complex.Basic

/-!
# Sliced pictures of coloured graphs in a disc and their values

A coloured graph in a disc, drawn in a square so that all legs leave through the bottom side and so
that it is in general position for the height, is cut by horizontal lines into slices with one
event each: a vertex all of whose half-edges go downwards, or the turn of an edge. Such a picture
is recorded by the sequence of its events. Its value in a pivotal category is the composite of the
morphisms of the events, read downwards, tensor factors from left to right.

The picture in the unit square is fixed by a recipe: the last slice fills the lower half, the
earlier ones are squeezed into the upper half, the points on a line are evenly spaced, edges are
straight between lines and events, and an event sits at the mean of the four neighbouring corners.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A sliced planar diagram with the line `L` of ends at the bottom: empty, or obtained from a
diagram by appending one slice below it. The slice has a vertex, whose ends all lie below it and
whose colour is a morphism from the unit to their tensor product, or the birth or the death of a
pair of opposite ends of one colour. A coloured graph in a disc is related to such diagrams by
`GraphData.Presents`.


-/
inductive SlicedNet : List (TangleEnd C) → Type (max u v)
  /-- The empty picture. -/
  | empty : SlicedNet []
  /-- Below a picture, a vertex between the ends `l` and `r`. -/
  | vertex (l r : List (TangleEnd C)) (N : SlicedNet (l ++ r)) (ends : List (TangleEnd C))
      (φ : 𝟙_ C ⟶ endsObject id ends) : SlicedNet (l ++ (ends ++ r))
  /-- Below a picture, a new pair of ends between `l` and `r`, joined by a turn. -/
  | birth (l r : List (TangleEnd C)) (N : SlicedNet (l ++ r)) (a : TangleEnd C) :
      SlicedNet (l ++ ([a, a.flip] ++ r))
  /-- Below a picture, two neighbouring ends of one colour and opposite directions joined by a
  turn. -/
  | death (l r : List (TangleEnd C)) (a : TangleEnd C)
      (N : SlicedNet (l ++ ([a, a.flip] ++ r))) : SlicedNet (l ++ r)

variable {C}

namespace SlicedNet

section Value

variable [PivotalCategory C]

/-- The morphism of a birth with left end `a`: the coevaluation of the direction of `a`. -/
def birthMap : ∀ a : TangleEnd C, 𝟙_ C ⟶ endsObject id [a, a.flip]
  | (X, true) => η_ X Xᘁ ≫ X ◁ (ρ_ Xᘁ).inv
  | (X, false) => pivotalCoevaluation X ≫ Xᘁ ◁ (ρ_ X).inv

/-- The morphism of a death with left end `a`: the evaluation of the direction of `a`. -/
def deathMap : ∀ a : TangleEnd C, endsObject id [a, a.flip] ⟶ 𝟙_ C
  | (X, true) => X ◁ (ρ_ Xᘁ).hom ≫ pivotalEvaluation X
  | (X, false) => Xᘁ ◁ (ρ_ X).hom ≫ ε_ X Xᘁ

/-- The value of a sliced diagram in `Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`, for its ends `V₁, …, Vₙ` from left to
right: the composite of the morphisms of the slices, the highest first, each with identities on
both sides.

-/
def value : ∀ {L : List (TangleEnd C)}, SlicedNet C L → (𝟙_ C ⟶ endsObject id L)
  | _, .empty => 𝟙 (𝟙_ C)
  | _, .vertex l r N ends φ => N.value ≫ padEnds id l r (s := []) (t := ends) φ
  | _, .birth l r N a => N.value ≫ padEnds id l r (s := []) (t := [a, a.flip]) (birthMap a)
  | _, .death l r a N => N.value ≫ padEnds id l r (s := [a, a.flip]) (t := []) (deathMap a)

end Value

/-- An edge piece of a picture: the two ends of a straight piece, first to last, and the colour
that it carries in that direction. -/
abbrev Segment (C : Type u) : Type u := ℂ × ℂ × C

/-- The first end of an edge piece. -/
@[simp]
abbrev Segment.start (s : Segment C) : ℂ := s.1

/-- The last end of an edge piece. -/
@[simp]
abbrev Segment.finish (s : Segment C) : ℂ := s.2.1

/-- The colour of an edge piece. -/
@[simp]
abbrev Segment.colour (s : Segment C) : C := s.2.2

/-- The affine parametrisation of a segment by `[0, 1]`. -/
def Segment.path (s : Segment C) (t : ℝ) : ℂ :=
  (1 - t : ℝ) * s.start + (t : ℝ) * s.finish

/-- A vertex of a picture: its position, its ends from left to right, its colour, and for each
end the segment that leaves it there. -/
abbrev PictureVertex (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Type (max u v) :=
  ℂ × Σ ends : List (TangleEnd C),
    (𝟙_ C ⟶ endsObject id ends) × (Fin ends.length → Segment C)

/-- The position of a vertex of a picture. -/
@[simp]
abbrev PictureVertex.point (w : PictureVertex C) : ℂ := w.1

/-- The ends of a vertex of a picture, from left to right. -/
@[simp]
abbrev PictureVertex.ends (w : PictureVertex C) : List (TangleEnd C) := w.2.1

/-- The colour of a vertex of a picture. -/
@[simp]
abbrev PictureVertex.colour (w : PictureVertex C) : 𝟙_ C ⟶ endsObject id w.ends := w.2.2.1

/-- The segment at each end of a vertex of a picture. -/
@[simp]
abbrev PictureVertex.segment (w : PictureVertex C) : Fin w.ends.length → Segment C := w.2.2.2

/-- The abscissa of the point number `i` among `n` evenly spaced points of a line. -/
def abscissa (n i : ℕ) : ℝ := (i + 1 : ℝ) / (n + 1)

/-- The place of point number `i` among `n` on the bottom side of the unit square. -/
def bottomPoint (n i : ℕ) : ℂ := ⟨abscissa n i, 0⟩

/-- The place of point number `i` among `n` on the line halfway up. -/
def middlePoint (n i : ℕ) : ℂ := ⟨abscissa n i, 1 / 2⟩

/-- The place of the event of the last slice, between `l` ends on the left and `r` on the right,
with `p` ends entering from above and `q` leaving below: the mean of the four neighbouring
corners. -/
def eventPoint (l r p q : ℕ) : ℂ :=
  ⟨((l : ℝ) / (l + p + r + 1) + (l + p + 1) / (l + p + r + 1) + l / (l + q + r + 1) +
    (l + q + 1) / (l + q + r + 1)) / 4, 1 / 4⟩

/-- The segment from `p` above to `q` below carried by an end: directed downwards for an end with
`true`, upwards for one with `false`. -/
def endSegment (p q : ℂ) (a : TangleEnd C) : Segment C :=
  bif a.2 then ⟨p, q, a.1⟩ else ⟨q, p, a.1⟩

/-- The map squeezing the unit square into its upper half. -/
def squeeze (z : ℂ) : ℂ := ⟨z.re, (1 + z.im) / 2⟩

/-- A segment squeezed into the upper half. -/
def Segment.squeeze (s : Segment C) : Segment C :=
  ⟨SlicedNet.squeeze s.start, SlicedNet.squeeze s.finish, s.colour⟩

/-- A vertex squeezed into the upper half. -/
def PictureVertex.squeeze (w : PictureVertex C) : PictureVertex C :=
  ⟨SlicedNet.squeeze w.point, w.ends, w.colour, fun i => (w.segment i).squeeze⟩

/-- The segments of the last slice of the ends beside the event, `p` ends entering it from above
and `q` leaving it below. -/
def passing (l r : List (TangleEnd C)) (p q : ℕ) : List (Segment C) :=
  (l.mapIdx fun i a =>
      endSegment (middlePoint (l.length + p + r.length) i)
        (bottomPoint (l.length + q + r.length) i) a) ++
    r.mapIdx fun i a =>
      endSegment (middlePoint (l.length + p + r.length) (l.length + p + i))
        (bottomPoint (l.length + q + r.length) (l.length + q + i)) a

/-- The segment of end number `i` of the ends `m` leaving the event of the last slice
downwards. -/
def outgoing (l r : List (TangleEnd C)) (m : List (TangleEnd C)) (i : Fin m.length) : Segment C :=
  endSegment (eventPoint l.length r.length 0 m.length)
    (bottomPoint (l.length + m.length + r.length) (l.length + i)) (m.get i)

/-- The segment of end number `i` of the ends `m` entering the event of the last slice from
above. -/
def incoming (l r : List (TangleEnd C)) (m : List (TangleEnd C)) (i : Fin m.length) : Segment C :=
  endSegment (middlePoint (l.length + m.length + r.length) (l.length + i))
    (eventPoint l.length r.length m.length 0) (m.get i)

/-- The edge pieces of the picture of a sliced picture in the unit square. -/
def segments : ∀ {L : List (TangleEnd C)}, SlicedNet C L → List (Segment C)
  | _, .empty => []
  | _, .vertex l r N ends _ =>
    N.segments.map Segment.squeeze ++ passing l r 0 ends.length ++
      List.ofFn (outgoing l r ends)
  | _, .birth l r N a =>
    N.segments.map Segment.squeeze ++ passing l r 0 2 ++ List.ofFn (outgoing l r [a, a.flip])
  | _, .death l r a N =>
    N.segments.map Segment.squeeze ++ passing l r 2 0 ++ List.ofFn (incoming l r [a, a.flip])

/-- The vertices of the picture of a sliced picture in the unit square. -/
def vertices : ∀ {L : List (TangleEnd C)}, SlicedNet C L → List (PictureVertex C)
  | _, .empty => []
  | _, .vertex l r N ends φ =>
    N.vertices.map PictureVertex.squeeze ++
      [⟨eventPoint l.length r.length 0 ends.length, ends, φ, outgoing l r ends⟩]
  | _, .birth _ _ N _ => N.vertices.map PictureVertex.squeeze
  | _, .death _ _ _ N => N.vertices.map PictureVertex.squeeze

end SlicedNet

end Canon.StringNet
