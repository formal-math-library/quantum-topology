/-
Two-point moves and handle slides on the data of trisection diagrams.
-/
import Canon.Published2.TrisectionCode.Crossings
import Mathlib.Data.List.Rotate

/-!
# Moves on trisection data

A trisection datum `Trisection.Code g` lists the crossings on the curves of a trisection diagram.
Two-point moves and handle slides of the diagram change these lists in a simple way, which is
described here. A closed curve may be read from any of its points, so that lists are compared up to
rotation.

## Main definitions

* `Published2.TrisectionCode.IsBigon D x y`: the crossings `x` and `y` bound a bigon.
* `Published2.TrisectionCode.IsTwoPointMove D D'`: one datum is the other one without the two
  crossings of a bigon.
* `Published2.TrisectionCode.IsHandleSlide D D' c i j`: the datum `D'` is `D` after a slide of the
  curve `i` of the colour `c` over the curve `j` of this colour.
-/

open Trisection

namespace Published2.TrisectionCode

attribute [local instance] lawfulBEq_sum

variable {g : ℕ}

/-- The crossings `x` and `y` of a trisection datum **bound a bigon**, or 2-gon: they have opposite
signs, and on both curves through `x` the crossing `y` is next to `x`.  On the surface that consists
of a ribbon neighbourhood of the curves and of discs glued to its boundary, these are the corners of a
disc with two sides.

See more: ccc-4-manifold-invariants p.28
See more: ccc-4-manifold-invariants p.29
Convention: a datum records the curves and not the regions between them; the two segments between `x` and `y` bound a disc when all regions of the diagram are discs. -/
def IsBigon (D : Code g) (x y : Crossing D) : Prop :=
  sign D y = -sign D x ∧ ∀ c i, x ∈ crossings D c i →
    ∃ l, (crossings D c i).IsRotated (x :: y :: l) ∨ (crossings D c i).IsRotated (y :: x :: l)

/-- The trisection datum `D'` is `D` without the two crossings of a bigon: `e` names its crossings
in `D`. -/
def IsBigonRemoval (D D' : Code g) : Prop :=
  ∃ (x y : Crossing D) (e : Crossing D' → Crossing D), IsBigon D x y ∧
    (∀ z, sign D' z = sign D (e z)) ∧
    ∀ c i, ((crossings D' c i).map e).IsRotated
      ((crossings D c i).filter fun z => z ≠ x ∧ z ≠ y)

/-- The trisection data `D` and `D'` differ by a **two-point move**: one of them is the other one
without the two crossings of a bigon.

See more: ccc-4-manifold-invariants p.28
Convention: the move is read off the lists of crossings, see `Published2.TrisectionCode.IsBigon`: the data of curves on one surface that differ by a two-point move are so related, and the surface is not recorded. -/
def IsTwoPointMove (D D' : Code g) : Prop :=
  IsBigonRemoval D D' ∨ IsBigonRemoval D' D

/-- The crossing `old x` and, when `x` is in the list `v`, the further crossing `new x` next to it:
after it if the sign of `x` is `ε`, and before it otherwise. -/
def doubled {D D' : Code g} (old new : Crossing D → Crossing D') (v : List (Crossing D)) (ε : ℤˣ)
    (x : Crossing D) : List (Crossing D') :=
  if x ∈ v then if sign D x = ε then [old x, new x] else [new x, old x] else [old x]

/-- The trisection datum `D'` arises from `D` by a **handle slide** of the curve `i` of the colour
`c` over another curve `j` of this colour. A crossing `x` of `D` becomes the crossing `old x` of
`D'`, and beside each crossing `x` of the curve `j` there is a further crossing `new x` of the slid
curve:

* the slid curve first runs through the crossings of the curve `i`, from the point where the arc of
  the slide begins, and then along the curve `j`, from the end of the arc, forwards when `δ = 1` and
  backwards when `δ = -1`; in the latter case the new crossings have the opposite signs;
* the other curves of the colour `c` are not changed;
* a curve of another colour passes `old x` and `new x` one after the other. Their order depends on
  the side `ε` of the curve `j` on which the slid curve runs, on the sign of `x`, and on whether the
  colour is the first or the second one after `c`.

See more: ccc-4-manifold-invariants p.29
See more: ccc-4-manifold-invariants p.40 ; ccc-4-manifold-invariants p.43 ; ccc-4-manifold-invariants p.44
Convention: the effect on the lists of the slide `Trisection.IsHandleSlide` of diagrams; the orientations of the two curves are arbitrary, while p.40 chooses them so that `δ = 1`; the arc meets no curve inside; a datum does not record the regions between the curves, so that the arc may join any two segments. -/
def IsHandleSlide (D D' : Code g) (c : Fin 3) (i j : Fin g) : Prop :=
  i ≠ j ∧ ∃ (δ ε : ℤˣ) (u v : List (Crossing D)) (old new : Crossing D → Crossing D'),
    (∀ x, sign D' (old x) = sign D x) ∧ (∀ x ∈ v, sign D' (new x) = δ * sign D x) ∧
    (crossings D c i).IsRotated u ∧ (crossings D c j).IsRotated v ∧
    (crossings D' c i).IsRotated
      (u.map old ++ (if δ = 1 then v else v.reverse).map new) ∧
    (∀ k, k ≠ i → (crossings D' c k).IsRotated ((crossings D c k).map old)) ∧
    (∀ k, (crossings D' (c + 1) k).IsRotated
      ((crossings D (c + 1) k).flatMap (doubled old new v ε))) ∧
    ∀ k, (crossings D' (c + 2) k).IsRotated
      ((crossings D (c + 2) k).flatMap (doubled old new v (-ε)))

end Published2.TrisectionCode
