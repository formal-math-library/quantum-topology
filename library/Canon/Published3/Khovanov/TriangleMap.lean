/-
Khovanov's isomorphism for the third Reidemeister move.
-/
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.SplitOff
import Canon.StatementNotions.TriangleIdentification
import Mathlib.LinearAlgebra.LinearPMap

/-!
# The isomorphism of the third Reidemeister move

A third Reidemeister move slides a strand of a link diagram `D` across the crossing `c` of two other
strands, which it meets at the crossings `a` and `b`.  The result is a diagram `D'`.  Khovanov's
proof of invariance under the move finds in the complex of each of the two diagrams a subcomplex
that carries the whole homology, and an isomorphism `ρ₃` between these two subcomplexes.  It is
defined here, as a linear map whose domain is the subcomplex of `D`.

## Main definitions

* `Published3.Khovanov.IsTriangle D D' a b c x y z e r Ψ`: the diagram `D'` is `D` after a third
  move in Khovanov's configuration;
* `Published3.Khovanov.triangleMap R h`: the isomorphism `ρ₃` of this move.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

/-- The diagram `D'` is `D` after a third Reidemeister move (`Diagram.PD.IsOmega3At`) in Khovanov's
configuration.  The last three crossings `a`, `b`, `c` of `D` are the corners of the triangle.  The
strand through `a` and `b` slides across `c`; the corner `x` of the triangle at `b` lies on the over
strand, and the other two corners `y` and `z`, at `a` and `c` in either order, on under strands.  In
`D'` the crossings are numbered as in `D`, except that those which `a` and `b` become are
exchanged. -/
def IsTriangle (D D' : PD) (a b c : D.Crossing) (x y z : D.Dart)
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D'.Dart) : Prop :=
  D.IsOmega3At D' x y z e r Ψ ∧ x.1 = b ∧ (y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) ∧
    D.isOver x = true ∧ D.isOver y = false ∧ D.isOver z = false ∧
    (a : ℕ) + 3 = D.numCrossings ∧ (b : ℕ) + 2 = D.numCrossings ∧ (c : ℕ) + 1 = D.numCrossings ∧
    ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ)

section IsTriangle

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} (h : IsTriangle D D' a b c x y z e r Ψ)

include h

theorem IsTriangle.isOmega3At : D.IsOmega3At D' x y z e r Ψ := h.1

theorem IsTriangle.fst_x : x.1 = b := h.2.1

theorem IsTriangle.fst_y_z : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a := h.2.2.1

theorem IsTriangle.isOver_x : D.isOver x = true := h.2.2.2.1

theorem IsTriangle.isOver_y : D.isOver y = false := h.2.2.2.2.1

theorem IsTriangle.isOver_z : D.isOver z = false := h.2.2.2.2.2.1

theorem IsTriangle.val_a : (a : ℕ) + 3 = D.numCrossings := h.2.2.2.2.2.2.1

theorem IsTriangle.val_b : (b : ℕ) + 2 = D.numCrossings := h.2.2.2.2.2.2.2.1

theorem IsTriangle.val_c : (c : ℕ) + 1 = D.numCrossings := h.2.2.2.2.2.2.2.2.1

theorem IsTriangle.val_apply (k : D.Crossing) :
    (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ) :=
  h.2.2.2.2.2.2.2.2.2 k

end IsTriangle

variable (R : Type u) [CommRing R]

/-- The part of a chain of `D` over the states that satisfy `P`. -/
def partOver (D : PD) (P : D.State → Prop) [DecidablePred P] :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  LinearMap.pi fun S => if P S.state then LinearMap.proj S else 0

/-- The map `β` of chains of `D`: the edges of the cube of smoothings that change the crossing `b`,
followed by the change of the crossing `a` from the 1-smoothing to the 0-smoothing, where it splits
off the circle through the dart `x`, which gets the label `1`. -/
def edgeCap (D : PD) (a b : D.Crossing) (x : D.Dart) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  splitOff R D a x false ∘ₗ edgeMap R D b

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- **Khovanov's isomorphism `ρ₃` of the third Reidemeister move** from `D` to `D'`.  Its domain is
the subcomplex of the chains `v + β v + w` of `D`, where `v` is a chain over the states with the
smoothings `1`, `0`, `0` at `a`, `b`, `c`, and `w` one over the states with the 1-smoothing at `c`.
The map `β` goes from the smoothings `1`, `0`, `0` to the smoothings `0`, `1`, `0`: it follows the
edge of the cube to `1`, `1`, `0`, and then labels by `1` the small circle in the place of the
triangle that appears over `0`, `1`, `0`.  For the smoothings of `v` and of `w` the diagrams `D` and
`D'` are isotopic in the plane, and so `v` and `w` are chains `J v` and `J w` of `D'`
(`StatementNotions.triangleIdentification`).  The isomorphism sends `v + β v + w` to
`J v + β' (J v) + J w`, where `β'` is the map of `D'` that corresponds to `β`.

See more: rasmussen-slice-genus p.18
Convention: the maps of the edges in `β` and `β'` carry no signs, which is right for the library's edge signs when the three crossings come last; the crossings of `D'` over `a` and `b` are numbered so that the source's `010` in `D'` is `0`, `1`, `0` at the crossings that `b`, `a`, `c` become. -/
def triangleMap (h : IsTriangle D D' a b c x y z e r Ψ) :
    (EnhancedState D → R) →ₗ.[R] (EnhancedState D' → R) :=
  let v := partOver R D fun s => s a = true ∧ s b = false ∧ s c = false
  let w := partOver R D fun s => s c = true
  let J := StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y
    h.isOver_z rfl rfl rfl h.isOmega3At
  { domain := LinearMap.range (v + edgeCap R D a b x ∘ₗ v + w)
    toFun := (J ∘ₗ v + edgeCap R D' (e a) (e b) (e b, x.2 + 2 + r b) ∘ₗ J ∘ₗ v + J ∘ₗ w) ∘ₗ
      Submodule.subtype _ }

end Published3.Khovanov
