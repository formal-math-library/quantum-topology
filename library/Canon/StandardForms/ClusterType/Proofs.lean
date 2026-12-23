/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StandardForms.ClusterType.SignSymmetrizable
import Canon.StandardForms.ClusterType.Proofs.SeriesClasses
import Canon.StandardForms.ClusterType.Statements

/-!
# The classification of series of cluster algebras of finite type: proof

The type is a complete invariant of the strong isomorphism class of a series of finite type.
-/

open Cluster Cluster.FiniteType Matrix
open ClusterAlgebra (CoefficientSemifield)

universe u

namespace StandardForms.ClusterType

/-- The classification of series of cluster algebras of finite type.

Route: finite type and the existence of a seed with counterpart of finite type are
`Cluster.finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved`, read on exchange types in
`StandardForms.ClusterType.isFiniteType_iff_exists_sameExchangeType`; independence of the seed is
`Cluster.sameCartanKillingType_of_reachable`, and every type occurs by
`Cluster.FiniteType.exists_symmetrizes_of_isFiniteTypeCartan`, a sign-skew-symmetric matrix with
that counterpart being skew-symmetrizable by
`StandardForms.ClusterType.isSkewSymmetrizable_of_isFiniteTypeCartan`. That one type means one
exchange type is `StandardForms.ClusterType.reach_of_abs_eq`: two orientations of a forest differ by
mutations at sinks, found with height functions. Strong isomorphism of series is equality of
exchange types, `StandardForms.ClusterType.isStronglyIsomorphicSeries_iff`, its converse read from
a seed over a semifield with one element. Departure from Fomin and Zelevinsky: that strongly
isomorphic series have one type is deduced from the invariance of the type under mutation. -/
theorem finiteTypeSeries_bijective_cartanKillingType_proved :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSkewSymmetrizable →
      (∀ (P : Type u) [CoefficientSemifield P] (F : Type u) [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin n)) (P' : Type u)
        [CoefficientSemifield P'] (F' : Type u) [Field F'] [Algebra (MonoidAlgebra ℤ P') F']
        (S' : SemifieldSeed P' F' (Fin n)),
        S.B = B → S'.B = B → (S.IsFiniteType ↔ S'.IsFiniteType)) ∧
      (IsFiniteTypeSeries.{u} B ↔ ∀ (P : Type u) [CoefficientSemifield P] (F : Type u) [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin n)),
        S.B = B → S.IsFiniteType)) ∧
    (∀ (P : Type u) [CoefficientSemifield P] (F : Type u) [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (n : ℕ) (S₀ : SemifieldSeed P F (Fin n)),
      S₀.IsFiniteType →
        (∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan) ∧
        ∀ S S', S₀.Reachable S → S₀.Reachable S' →
          S.B.cartanCounterpart.IsFiniteTypeCartan → S'.B.cartanCounterpart.IsFiniteTypeCartan →
            S.B.cartanCounterpart.SameCartanKillingType S'.B.cartanCounterpart) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), C.IsFiniteTypeCartan →
      (∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable ∧ B.cartanCounterpart = C) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℤ, ClusterType.IsSignSkewSymmetric B → B.cartanCounterpart = C →
        B.IsSkewSymmetrizable ∧ IsFiniteTypeSeries.{u} B) ∧
    (∀ (n n' : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (B' : Matrix (Fin n') (Fin n') ℤ),
      B.IsSkewSymmetrizable → B'.IsSkewSymmetrizable →
        ∀ M ∈ mutationClass B, ∀ M' ∈ mutationClass B',
          M.cartanCounterpart.IsFiniteTypeCartan → M'.cartanCounterpart.IsFiniteTypeCartan →
          M.cartanCounterpart.SameCartanKillingType M'.cartanCounterpart →
            (∃ N ∈ mutationClass B, ∃ e : Fin n ≃ Fin n', Matrix.reindex e e N = B') ∧
            ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P B B') ∧
    ∃ type : FiniteTypeSeriesClass.{u} → CartanKillingType,
      Function.Bijective type ∧
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsFiniteTypeSeries.{u} B) (P : Type u)
        [CoefficientSemifield P] (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S : SemifieldSeed P F (Fin n)), S.B = B →
        ∀ T, S.Reachable T → ∀ hT : T.B.cartanCounterpart.IsFiniteTypeCartan,
          type (FiniteTypeSeriesClass.mk B hB) = CartanKillingType.mk T.B.cartanCounterpart hT := by
  refine ⟨fun n B hB => ⟨fun P _ F _ _ S P' _ F' _ _ S' hS hS' => ?_, fun h P _ F _ _ S hS => ?_,
    fun h => ?_⟩, fun P _ F _ _ n S₀ hfin => ?_, fun n C hC => ?_,
    fun n n' B B' hB hB' M hM M' hM' hf hf' htype => ?_, exists_bijective_type⟩
  · rw [isFiniteType_iff_exists_sameExchangeType, isFiniteType_iff_exists_sameExchangeType, hS,
      hS']
  · exact isFiniteType_of_isFiniteTypeSeries S (hS ▸ h)
  · let := CoefficientSemifield.isDomain_groupRing (ClusterAlgebra.TropicalSemifield PEmpty.{u + 1})
    obtain ⟨S, -, hS⟩ := exists_seed (P := ClusterAlgebra.TropicalSemifield PEmpty.{u + 1})
      (fun _ => 1) B hB
    exact ⟨_, _, _, _, _, S, hS, h _ _ S hS⟩
  · exact ⟨(finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved S₀).1 hfin,
      fun S S' hS hS' h h' => sameCartanKillingType_of_reachable (hS.symm.trans hS') h h'⟩
  · obtain ⟨B₀, ⟨d, hd⟩, hBC₀⟩ := exists_symmetrizes_of_isFiniteTypeCartan hC
    refine ⟨⟨B₀, ⟨d, hd⟩, hBC₀⟩, fun B hsign hBC => ?_⟩
    have hfin : B.cartanCounterpart.IsFiniteTypeCartan := hBC.symm ▸ hC
    have hB := isSkewSymmetrizable_of_isFiniteTypeCartan hsign hfin
    exact ⟨hB, isFiniteTypeSeries_iff.2 ⟨hB, B, hB, SameExchangeType.refl B, hfin⟩⟩
  · have hBM : SameExchangeType B M := sameExchangeType_of_reach hM
    have hBM' : SameExchangeType B' M' := sameExchangeType_of_reach hM'
    have hMS := isSkewSymmetrizable_of_sameExchangeType hB hBM
    have hMS' := isSkewSymmetrizable_of_sameExchangeType hB' hBM'
    have hBB' : SameExchangeType B B' := hBM.trans
      (((sameExchangeType_iff_sameCartanKillingType hMS hMS' hf hf').2 htype).trans hBM'.symm)
    refine ⟨?_, fun P _ => isStronglyIsomorphicSeries_iff.2 ⟨hB, hB', hBB'⟩⟩
    obtain ⟨e, he⟩ := hBB'.symm
    exact ⟨_, Quiv.Reach.symm he, e.symm, by ext i j; simp⟩

end StandardForms.ClusterType
