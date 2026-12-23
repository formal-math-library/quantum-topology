/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Stellar
import Canon.StateSum.Invariant

/-!
# The Barrett–Westbury invariant of oriented singular 3-manifolds

The statement of the main theorem of Barrett and Westbury: the state sum of a finite semisimple
spherical category of non-zero dimension is a piecewise-linear invariant of oriented singular
3-manifolds.  It takes the same value on any two triangulations of oriented singular 3-manifolds
that are related by an orientation-preserving piecewise-linear homeomorphism, whatever the total
orders of their vertices, and it does not depend on the system of simple objects used as labels.
-/

open CategoryTheory

universe u w u₁ v₁

namespace StateSum

/-- **The Barrett–Westbury invariant.**  Let `C` be a finite semisimple spherical category over
a field `k` whose dimension is not zero, and let `J` and `J'` be two sets of simple objects of
`C`, each containing exactly one object from every isomorphism class of simple objects.  Then the
state sum computed with the labels `J`, as a function of a complex whose vertices carry a total
order together with the set of its positively ordered tetrahedra, is an invariant of oriented
singular 3-manifolds: it takes the same value on any two oriented singular 3-manifolds related
by an orientation-preserving piecewise-linear homeomorphism, whatever their triangulations and
the total orders of their vertices.  Moreover, on every oriented singular 3-manifold the state
sums computed with `J` and with `J'` are equal: the invariant does not depend on the simple
objects chosen.

The relation is given by stellar moves that carry the orientations along.  Two oriented singular
3-manifolds are so related exactly when some piecewise-linear homeomorphism between their
realisations preserves the orientations:
`ComparisonTheorems.OrientedPL.isOrientedStellarEquivalent_iff_exists_isPLHomeomorphism`.

Catalogue: qt-thm-barrett-westbury-state-sum-invariant-of-3-manifolds
Convention: a closed oriented 3-manifold is taken in triangulated form, where it is an oriented singular 3-manifold (one whose vertex links are 2-spheres); the invariance stated for all oriented singular 3-manifolds thus holds in particular for the closed oriented 3-manifolds.
First proved or stated (we believe): Barrett, Westbury (1996), Invariants of piecewise-linear 3-manifolds. -/
theorem isPLInvariant_invariant {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] (hC : IsFiniteSemisimpleSpherical k C)
    (J J' : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hJ' : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J' ∧ Nonempty (X ≅ (a : C)))
    (hK : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    PreAbstractSimplicialComplex.IsPLInvariant
        (fun (V : Type w) (_ : LinearOrder V) (M : PreAbstractSimplicialComplex V)
          (P : Set (Fin 4 → V)) => invariant k J M P) ∧
      ∀ (V : Type w) [LinearOrder V] (M : PreAbstractSimplicialComplex V)
        (P : Set (Fin 4 → V)), M.IsSingularManifold → M.IsOrientation P →
        invariant k J M P = invariant k J' M P :=
  sorry

end StateSum
