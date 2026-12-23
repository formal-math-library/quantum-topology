import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# Boundary curves and the localised skein algebra

The boundary curves of a marked surface are the simple curves homotopic into the boundary. The
localised skein algebra is the universal algebra under the Muller algebra in which their classes
become units.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsBoundaryCurve`;
* `Canon.MarkedSurface.LocalizedSkeinAlgebra`, `Canon.MarkedSurface.MullerAlgebra.toLocalized`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

/-- A boundary curve: one simple curve homotopic into the boundary, that is, either an arc which
together with a segment of the boundary free of marked points bounds a disc without marked points
inside, or a loop which bounds an annulus without marked points together with a boundary circle.

-/
def CurveDiagram.IsBoundaryCurve {S : MarkedSurface} (D : CurveDiagram S) : Prop :=
  D.numCurves = 1 ∧ D.IsIrreducible ∧ ∀ i,
    (D.isArc i = true ∧ ∃ f : ℂ → S.carrier, ContinuousOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, f z = f w →
        z = w ∨ z = 1 ∧ w = -1 ∨ z = -1 ∧ w = 1) ∧
      f '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = D.component i ∧
      f '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ S.boundary ∧
      Disjoint (f '' {z | ‖z‖ = 1 ∧ z.im < 0 ∨ ‖z‖ < 1}) (S.marked : Set S.carrier)) ∨
    (D.isArc i = false ∧ ∃ f : Circle × unitInterval → S.carrier, Topology.IsEmbedding f ∧
      f '' {p | p.2 = 0} = D.component i ∧ f '' {p | p.2 = 1} ⊆ S.boundary ∧
      Disjoint (range f) (S.marked : Set S.carrier))

variable (S : MarkedSurface) (R : Type*) [CommRing R] (v : Rˣ)

open FreeAlgebra in
/-- The relations of the localised skein algebra: the first sort of generators multiply and add
as in the Muller algebra, and each generator of the second sort is a two-sided inverse of the
class of its boundary curve. -/
def localizationRelation
    (a b : FreeAlgebra R (MullerAlgebra S R v ⊕ {L : Link S // L.IsBoundaryCurve})) : Prop :=
  (∃ x y, a = ι R (.inl (x + y)) ∧ b = ι R (.inl x) + ι R (.inl y)) ∨
  (∃ x y, a = ι R (.inl (x * y)) ∧ b = ι R (.inl x) * ι R (.inl y)) ∨
  (∃ r : R, a = ι R (.inl (algebraMap R (MullerAlgebra S R v) r)) ∧ b = algebraMap R _ r) ∨
  (∃ L, a = ι R (.inl (MullerAlgebra.mk R v L.1)) * ι R (.inr L) ∧ b = 1) ∨
  (∃ L, a = ι R (.inr L) * ι R (.inl (MullerAlgebra.mk R v L.1)) ∧ b = 1)

/-- The localised skein algebra: the abstract localisation of the Muller algebra at the classes
of the boundary curves, that is, the universal algebra under the Muller algebra in which each of
these classes becomes a unit.

-/
def LocalizedSkeinAlgebra : Type _ := RingQuot (localizationRelation S R v)

instance : Ring (LocalizedSkeinAlgebra S R v) :=
  inferInstanceAs (Ring (RingQuot (localizationRelation S R v)))

instance : Algebra R (LocalizedSkeinAlgebra S R v) :=
  inferInstanceAs (Algebra R (RingQuot (localizationRelation S R v)))

/-- The quotient map onto the localised skein algebra. -/
def LocalizedSkeinAlgebra.ofFree :
    FreeAlgebra R (MullerAlgebra S R v ⊕ {L : Link S // L.IsBoundaryCurve}) →ₐ[R]
      LocalizedSkeinAlgebra S R v :=
  RingQuot.mkAlgHom R (localizationRelation S R v)

variable {S R v}

lemma LocalizedSkeinAlgebra.ofFree_rel
    {a b : FreeAlgebra R (MullerAlgebra S R v ⊕ {L : Link S // L.IsBoundaryCurve})}
    (h : localizationRelation S R v a b) : ofFree S R v a = ofFree S R v b :=
  RingQuot.mkAlgHom_rel R h

variable (R v)

open LocalizedSkeinAlgebra FreeAlgebra in
/-- The map of the Muller algebra to the localised skein algebra.
-/
def MullerAlgebra.toLocalized : MullerAlgebra S R v →ₐ[R] LocalizedSkeinAlgebra S R v where
  toFun x := ofFree S R v (ι R (.inl x))
  map_one' := by simpa using ofFree_rel (S := S) (v := v) (.inr (.inr (.inl ⟨(1 : R), rfl, rfl⟩)))
  map_mul' x y := (ofFree_rel (.inr (.inl ⟨x, y, rfl, rfl⟩))).trans (map_mul _ _ _)
  map_zero' := by simpa using ofFree_rel (S := S) (v := v) (.inr (.inr (.inl ⟨(0 : R), rfl, rfl⟩)))
  map_add' x y := (ofFree_rel (.inl ⟨x, y, rfl, rfl⟩)).trans (map_add _ _ _)
  commutes' r := (ofFree_rel (.inr (.inr (.inl ⟨r, rfl, rfl⟩)))).trans (AlgHom.commutes _ r)

end Canon.MarkedSurface
