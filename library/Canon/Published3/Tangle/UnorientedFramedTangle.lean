/-
Framed unoriented tangles: sliced diagrams up to the framed Turaev moves, and their category.
-/
import Canon.Diagram.StripTangle
import Mathlib.CategoryTheory.Category.Basic

/-!
# Framed unoriented tangles

A framed tangle without directions is drawn in the plane, with the framing of the plane, and its
diagram is cut by horizontal lines into rows of elementary pieces, the sliced diagrams of
`Diagram.IsSliced`.  Two sliced diagrams present the same framed tangle when they are joined by
Turaev's moves, with the first of these in its framed form: a curl cannot be removed, but two
opposite curls on one strand can.  Framed tangles are the morphisms of a category whose objects
are the numbers of end points.

## Main definitions

* `Published3.UnorientedSlicedTangle b t`: the sliced diagrams with `b` ends below and `t` above.
* `UnorientedSlicedTangle.comp`: stacking.
* `UnorientedSlicedTangle.IsFramedMove`, `UnorientedSlicedTangle.IsFramedStep`: the moves, on the
  strands that take part and inside a diagram.
* `Published3.UnorientedFramedTangle b t`: the framed tangles with `b` ends below and `t` above.
* `Published3.UnorientedFramedTangleCategory.category`: their category.
-/

open CategoryTheory Diagram Diagram.Sliced

namespace Published3

/-- The sliced diagrams of unoriented tangles with `b` end points at the bottom and `t` end points
at the top: words of rows of elementary pieces, listed from the top row down. -/
def UnorientedSlicedTangle (b t : ℕ) : Type :=
  {w : List (List Elementary) // IsSliced w b t}

namespace UnorientedSlicedTangle

variable {b m t : ℕ}

/-- The rows of elementary pieces of a sliced diagram, from the top row down. -/
def rows (D : UnorientedSlicedTangle b t) : List (List Elementary) :=
  D.1

/-- The composite of two sliced diagrams of unoriented tangles: the second diagram `E` is put on
top of the first diagram `D`, when `D` has as many end points at its top as `E` has at its bottom.

See more: cdm-vassiliev-book p.28
Convention: the lower diagram comes first, as in the composition of maps; the source writes this product `E · D`. -/
def comp (D : UnorientedSlicedTangle b m) (E : UnorientedSlicedTangle m t) :
    UnorientedSlicedTangle b t :=
  ⟨E.1 ++ D.1, isSliced_stack E.2 D.2⟩

/-- A vertical strand with a curl on its right whose crossing is `c`: a minimum on the right of the
strand, the crossing of the strand with the left leg of the minimum, and a maximum that joins the
right one of the crossing strands to the right leg. -/
def curl (c : Elementary) : List (List Elementary) :=
  [[.id, .max], [c, .id], [.id, .min]]

/-- The Turaev moves for framed tangles without directions, drawn on the strands that take part:
the word `L` of rows may be replaced by the word `R`, or the other way round.

* The framed first move: two opposite curls on a vertical strand, one above the other in either
  order, may be removed.
* All the other Turaev moves, which do not change the framing of the plane: the changes of heights,
  the second and the third Reidemeister move, the straightening of a maximum next to a minimum, and
  a crossing pushed over a maximum.  These are the moves of regular isotopy.

See more: cdm-vassiliev-book p.33
See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.33
See more: przytycki-skein-modules-handbook p.29
Convention: the framed first move is the removal of two adjacent opposite curls; with the other moves it also turns a curl on the right of a strand into the curl of the same sign on the left. -/
def IsFramedMove (L R : List (List Elementary)) : Prop :=
  R = [[.id]] ∧ (L = curl .crossPos ++ curl .crossNeg ∨ L = curl .crossNeg ++ curl .crossPos) ∨
    IsLocalRegularMove L R

/-- The word `w'` is obtained from the word `w` by one framed Turaev move inside a diagram: some
consecutive rows of `w` are the left side of a move, with the same numbers `l` and `r` of further
vertical strands on the left and on the right of each of them, and `w'` has the right side of the
move, with the same vertical strands, in their place.

See more: cdm-vassiliev-book p.31 -/
def IsFramedStep (w w' : List (List Elementary)) : Prop :=
  ∃ (u v L R : List (List Elementary)) (l r : ℕ), IsFramedMove L R ∧
    w = u ++ L.map (pad l r) ++ v ∧ w' = u ++ R.map (pad l r) ++ v

/-- A framed Turaev move may be made under further rows. -/
theorem IsFramedStep.prepend {w w' : List (List Elementary)} (h : IsFramedStep w w')
    (a : List (List Elementary)) : IsFramedStep (a ++ w) (a ++ w') := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := h
  exact ⟨a ++ u, v, L, R, l, r, hm, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-- A framed Turaev move may be made above further rows. -/
theorem IsFramedStep.append {w w' : List (List Elementary)} (h : IsFramedStep w w')
    (a : List (List Elementary)) : IsFramedStep (w ++ a) (w' ++ a) := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := h
  exact ⟨u, v ++ a, L, R, l, r, hm, by rw [List.append_assoc], by rw [List.append_assoc]⟩

/-- Two sliced diagrams with the same numbers of end points present the same framed tangle when
they are joined by a chain of such diagrams, each obtained from the one before by a framed Turaev
move or by the inverse of one. -/
def framedSetoid (b t : ℕ) : Setoid (UnorientedSlicedTangle b t) :=
  Relation.EqvGen.setoid fun D E => IsFramedStep D.1 E.1

/-- Stacking is compatible with the relation of `framedSetoid` in the lower diagram. -/
theorem framedSetoid_comp_left {D D' : UnorientedSlicedTangle b m} (h : (framedSetoid b m).r D D')
    (E : UnorientedSlicedTangle m t) : (framedSetoid b t).r (D.comp E) (D'.comp E) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (h.prepend E.1)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Stacking is compatible with the relation of `framedSetoid` in the upper diagram. -/
theorem framedSetoid_comp_right (D : UnorientedSlicedTangle b m)
    {E E' : UnorientedSlicedTangle m t} (h : (framedSetoid m t).r E E') :
    (framedSetoid b t).r (D.comp E) (D.comp E') := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (h.append D.1)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end UnorientedSlicedTangle

open UnorientedSlicedTangle

/-- The framed unoriented tangles with `b` end points at the bottom and `t` end points at the top,
up to isotopy: the sliced diagrams with these numbers of end points, two of them giving the same
framed tangle when a finite sequence of framed Turaev moves and their inverses leads from one to
the other.

See more: cdm-vassiliev-book p.33
Convention: a framed tangle is given by a diagram with the framing of the plane, and isotopy by the framed Turaev moves, which present it by the source's theorem. -/
def UnorientedFramedTangle (b t : ℕ) : Type :=
  Quotient (framedSetoid b t)

namespace UnorientedFramedTangle

/-- The composite of two framed tangles: the second one is stacked on top of the first one.

See more: costantino-le-stated-skein p.48 -/
def comp {b m t : ℕ} :
    UnorientedFramedTangle b m → UnorientedFramedTangle m t → UnorientedFramedTangle b t :=
  Quotient.map₂ UnorientedSlicedTangle.comp fun _ D' hD E _ hE =>
    Relation.EqvGen.trans _ _ _ (framedSetoid_comp_left hD E) (framedSetoid_comp_right D' hE)

end UnorientedFramedTangle

/-- The objects of the category of framed unoriented tangles: the numbers of end points on a
horizontal line.  The morphisms from `b` to `t` are the framed tangles with `b` end points at the
bottom and `t` end points at the top, the composite of two of them has the second one on top of the
first one, and the identities are the tangles of vertical strands.

See more: costantino-le-stated-skein p.48
See more: standard textbooks
Convention: tangles are drawn upwards, from the source at the bottom to the target at the top; in the cited source they run from right to left. -/
def UnorientedFramedTangleCategory : Type :=
  ℕ

/-- The category of framed unoriented tangles.  The morphisms from `b` to `t` are the framed tangles
with `b` end points at the bottom and `t` end points at the top, the composite of two of them has
the second one on top of the first one, and the identities are the tangles of vertical strands.

See more: costantino-le-stated-skein p.48
See more: standard textbooks
Convention: tangles are drawn upwards, from the source at the bottom to the target at the top; in the cited source they run from right to left. -/
instance UnorientedFramedTangleCategory.category : Category UnorientedFramedTangleCategory where
  Hom b t := UnorientedFramedTangle b t
  id b := Quotient.mk _ ⟨[], (rfl : (b : ℕ) = b)⟩
  comp := UnorientedFramedTangle.comp
  id_comp f := Quotient.inductionOn f fun D =>
    congrArg (Quotient.mk _) (Subtype.ext (by simp [UnorientedSlicedTangle.comp]))
  comp_id f := Quotient.inductionOn f fun D =>
    congrArg (Quotient.mk _) (Subtype.ext (by simp [UnorientedSlicedTangle.comp]))
  assoc f g h := Quotient.inductionOn₃ f g h fun D E F =>
    congrArg (Quotient.mk _) (Subtype.ext (by simp [UnorientedSlicedTangle.comp]))

end Published3
