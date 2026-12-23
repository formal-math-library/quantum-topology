/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Invariant.Statements
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.StateSum.FamilyInvariance

/-!
# The Barrett–Westbury invariant of oriented singular 3-manifolds: proof

The proof of `StateSum.isPLInvariant_invariant` follows Barrett and Westbury.
On an oriented singular manifold the state sum invariant is the state sum of the family of the
chosen simple objects (`invariant_eq_familyInvariant`), and the state sums of two complete
families of pairwise non-isomorphic simple objects on two oriented singular manifolds related by
an orientation-preserving piecewise-linear homeomorphism are equal
(`familyInvariant_eq_of_orientedPLHomeomorphic`).  Together they give
`invariant_eq_of_orientedPLHomeomorphic`; the theorem is its case of one system of simple objects
together with its case of one manifold.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

universe u w u₁ v₁

namespace StateSum

/-- **The Barrett–Westbury invariant.**  For a finite semisimple spherical category of non-zero
dimension, the state sum computed with a system of simple objects is a piecewise-linear
invariant of oriented singular 3-manifolds, and it does not depend on the system.

Route: the proof of Barrett and Westbury in their Section 5. Proposition 3.3 (independence of the
simple objects chosen, from Lemma 3.2) is `StateSum.LabelModel.combSum_eq_of_equivalence` applied to
`StateSum.categoryLabelModel_equivalence`. Theorem 3.9 (a combinatorial isomorphism preserves the
state sum, whatever the simplicial structures of the two complexes; in particular the state sum does
not depend on the total order of the vertices) is `StateSum.LabelModel.combSum_map` applied to
`StateSum.categoryLabelModel_swapData`. Theorem 4.11 with Lemmas 4.8 and 4.9 (every stellar move of
a singular manifold is a sequence of elementary moves) is
`PreAbstractSimplicialComplex.eqvGen_isStellarMove_eq`. Of Proposition 5.2, the Biedenharn–Elliott
identity is `StateSum.categoryLabelModel_isTwoThree`, and orthogonality enters in the summed and
traced form in which Lemma 5.3 needs it, `StateSum.sum_posWeight_mul_negWeight_at`; Lemma 5.3 is
`StateSum.categoryLabelModel_isOneFour`, with Lemma 2.14 in the form
`StateSum.sum_scalarTraceForm_id_mul_finrank`. The invariance under the elementary moves of orders 2
and 3 that the source draws from these is `StateSum.combSum_flip_two_three` and
`StateSum.combSum_flip_one_four`, brought from the standard position to any position by
`StateSum.normalized_combSum_eq_of_isOrientedFlip`; all is assembled in
`StateSum.LabelModel.normalized_combSum_eq_of_orientedPLHomeomorphic` and, for two complete families
of simple objects, in `StateSum.familyInvariant_eq_of_orientedPLHomeomorphic`, which gives
`StateSum.invariant_eq_of_orientedPLHomeomorphic`: the equality of the state sums of two related
oriented singular manifolds, computed with two systems of simple objects. Departures: the state sum
is handled as a sum of products of scalar weights in dual bases of the trace pairing
(`StateSum.invariant_eq_familyInvariant` and `StateSum.familyInvariant_eq_combSum`, independent of
the bases by `StateSum.LabelModel.finsum_finprod_tetWeight_eq`), not as a trace of linear maps
between state spaces of complexes and discs; Theorem 3.9 is proved by moving one vertex at a time,
in the new order, beneath all those not yet moved (`StateSum.LabelModel.combSum_map_of_forall_lt`),
with the bending maps of `StateSum.traceDualOfIso`, not through the action of the symmetric group on
the state spaces of Definition 3.7; the crossing Lemma 5.4 is replaced by the completeness relation
`StateSum.sum_tr_id_smul_sum_comp`; and piecewise-linear homeomorphism is taken in the stellar form
of Theorem 4.5, which the source quotes from Alexander. -/
theorem isPLInvariant_invariant_proved {k : Type u} [Field k] {C : Type u₁}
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
  ⟨fun _ _ _ _ M P N Q hM hN h =>
      invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hK M P N Q hM h.1 hN h.2.1 h,
    fun _ _ M P hM hP =>
      invariant_eq_of_orientedPLHomeomorphic hC J J' hJ hJ' hK M P M P hM hP hM hP
        (IsPLInvariant.OrientedPLHomeomorphic.refl hP hM.finite_vertices.countable)⟩

end StateSum
