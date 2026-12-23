import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.HalfPlaneDiagrams
import Canon.Published2.StatedSkein.Relators

/-!
# Tests for the relators of the stated skein module

* The two kinds of relators together generate the defining relations of the stated skein module;
  the first kind alone gives the skein module of stated tangles without boundary relations.
* Examples in the half-plane: a trivial loop, the trivial arcs and the exchange of two states.  With
  other states the elements of the first and of the third boundary relation are no relators.
* A surface without boundary has no boundary relators.
-/

namespace Published2.StatedSkein.RelatorsSanity

open scoped Manifold ContDiff
open Skein Finsupp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
  (r : Rˣ)

/-- The relators of both kinds are the generators of the defining relations. -/
theorem kauffmanRelators_union_boundaryRelators :
    kauffmanRelators o R (r ^ 2) ∪ boundaryRelators o R r = statedSkeinRelators o R r := by
  have h (x : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :
      (∃ (μ : ℤˣ) (T T' : StatedSurfaceTangle I S),
        StatedTangle.IsTrivialArcUnion o μ μ T T' ∧ x = single (Quot.mk _ T') 1) ↔
      ∃ T T' : StatedSurfaceTangle I S, (StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
        StatedTangle.IsTrivialArcUnion o (-1) (-1) T T') ∧ x = single (Quot.mk _ T') 1 := by
    constructor
    · rintro ⟨μ, T, T', hT, hx⟩
      rcases Int.units_eq_one_or μ with rfl | rfl
      exacts [⟨T, T', Or.inl hT, hx⟩, ⟨T, T', Or.inr hT, hx⟩]
    · rintro ⟨T, T', hT | hT, hx⟩
      exacts [⟨1, T, T', hT, hx⟩, ⟨-1, T, T', hT, hx⟩]
  simp only [kauffmanRelators, boundaryRelators, statedSkeinRelators, h, Set.union_assoc]

/-- The relators of both kinds generate the submodule by which the stated skein module is
divided. -/
theorem span_union : Submodule.span R (kauffmanRelators o R (r ^ 2) ∪ boundaryRelators o R r) =
    statedSkeinSubmodule o R r := by
  rw [kauffmanRelators_union_boundaryRelators]
  rfl

/-- The Kauffman relators alone generate the submodule by which the skein module without boundary
relations is divided. -/
theorem span_kauffmanRelators (A : Rˣ) : Submodule.span R (kauffmanRelators o R A) =
    TangleSkein.relSubmodule o (I.boundary S) ℤˣ R A :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- A surface without boundary has no boundary relators. -/
theorem boundaryRelators_eq_empty (h : I.boundary S = ∅) : boundaryRelators o R r = ∅ := by
  have hψ (ψ) : ¬ IsOrientedHalfDisc o ψ := fun hψ => by
    have h0 := (hψ.2.2.2 0).2 rfl
    rw [h] at h0
    exact h0
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ((⟨T, T', ⟨ψ, -, hT, -⟩, -⟩ | ⟨μ, T, T', ⟨ψ, -, hT, -⟩, -⟩) |
    ⟨T₁, T₂, T₃, ⟨ψ, -, hT, -⟩, -⟩)
  exacts [hψ ψ hT, hψ ψ hT, hψ ψ hT]

section HalfPlane

/-- A trivial loop in the half-plane. -/
theorem loop_mem_kauffmanRelators (A : Rˣ) :
    single (Quot.mk _ (flatLoop ℤˣ)) 1 + ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈ kauffmanRelators halfPlaneOrientation R A :=
  Or.inr ⟨_, _, isTrivialLoopUnion_flatLoop, rfl⟩

/-- The trivial arc of the half-plane with the state `+` on its higher and `-` on its lower end. -/
theorem arc_pos_neg_mem_boundaryRelators :
    single (Quot.mk _ (returnTangle (1 : ℤˣ) (-1))) 1 -
      ((r⁻¹ : Rˣ) : R) • single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
        boundaryRelators halfPlaneOrientation R r :=
  Or.inl (Or.inl ⟨_, _, isTrivialArcUnion_returnTangle 1 (-1), rfl⟩)

/-- The trivial arcs of the half-plane with equal states. -/
theorem arc_same_mem_boundaryRelators (μ : ℤˣ) :
    single (Quot.mk _ (returnTangle μ μ)) 1 ∈ boundaryRelators halfPlaneOrientation R r :=
  Or.inl (Or.inr ⟨μ, _, _, isTrivialArcUnion_returnTangle μ μ, rfl⟩)

/-- The exchange of the states of two strands that end on the boundary of the half-plane. -/
theorem exchange_mem_boundaryRelators :
    single (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) 1 -
        ((r ^ 4 : Rˣ) : R) • single (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1))) 1 -
          ((r⁻¹ : Rˣ) : R) • single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
      boundaryRelators halfPlaneOrientation R r :=
  Or.inr ⟨_, _, _, isStateExchange_exchangeArc (-1) 1, rfl⟩

/-- **The states of the first boundary relator.**  The trivial arc of the half-plane enters it only
with the state `+` on the higher and `-` on the lower end: with any other states the element is no
relator when `3 = 0` and `r ^ 2 = -1` in the ring of coefficients. -/
theorem arc_mem_boundaryRelators_iff [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) : single (Quot.mk _ (returnTangle μ ν)) 1 -
      ((r⁻¹ : Rˣ) : R) • single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
        boundaryRelators halfPlaneOrientation R r ↔ μ = 1 ∧ ν = -1 := by
  refine ⟨fun h => ?_, fun ⟨hμ, hν⟩ => hμ ▸ hν ▸ arc_pos_neg_mem_boundaryRelators R r⟩
  have := HalfPlaneBand.t2Space_euclideanHalfSpace
  have h' : StatedSkein.mk halfPlaneOrientation R r (returnTangle μ ν) -
      ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
      ((kauffmanRelators_union_boundaryRelators halfPlaneOrientation R r).subset (Or.inr h)))
  have hw := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h'
  rw [map_sub, map_smul, StatedSkein.endWeightFunctional_mk, StatedTangle.endWeight_returnTangle,
    StatedSkein.endWeightFunctional_mk_of_ends_eq_empty h3 hr _ fun _ => rfl, map_zero,
    smul_eq_mul, ← mul_sub, Units.mul_right_eq_zero] at hw
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · simp at hw
  · exact ⟨rfl, rfl⟩
  · push_cast at hw
    exact absurd (by linear_combination hw) (one_ne_zero (α := R))
  · simp at hw

/-- **The states of the third boundary relator.**  Two strands that end on the boundary of the
half-plane enter it only with the state `-` on the higher and `+` on the lower end: with any other
states the element is no relator when `3 = 0` and `r ^ 2 = -1` in the ring of coefficients. -/
theorem exchange_mem_boundaryRelators_iff [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (μ ν : ℤˣ) : single (Quot.mk _ (exchangeArc μ ν)) 1 -
        ((r ^ 4 : Rˣ) : R) • single (Quot.mk _ (exchangeArc ν μ)) 1 -
          ((r⁻¹ : Rˣ) : R) • single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
      boundaryRelators halfPlaneOrientation R r ↔ μ = -1 ∧ ν = 1 := by
  refine ⟨fun h => ?_, fun ⟨hμ, hν⟩ => hμ ▸ hν ▸ exchange_mem_boundaryRelators R r⟩
  have := HalfPlaneBand.t2Space_euclideanHalfSpace
  have h' : StatedSkein.mk halfPlaneOrientation R r (exchangeArc μ ν) -
      ((r ^ 4 : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeArc ν μ) -
      ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
      ((kauffmanRelators_union_boundaryRelators halfPlaneOrientation R r).subset (Or.inr h)))
  have hw := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h'
  have h4 : ((r ^ 4 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val, pow_mul (r : R) 2 2, hr]
    norm_num
  rw [map_sub, map_sub, map_smul, map_smul, StatedSkein.endWeightFunctional_mk,
    StatedSkein.endWeightFunctional_mk, StatedTangle.endWeight_exchangeArc,
    StatedTangle.endWeight_exchangeArc, StatedSkein.endWeightFunctional_mk_of_ends_eq_empty h3 hr _
      fun _ => rfl, map_zero, smul_eq_mul, smul_eq_mul, h4, one_mul, ← mul_sub, ← mul_sub,
    Units.mul_right_eq_zero] at hw
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · simp at hw
  · push_cast at hw
    exact absurd (by linear_combination hw + 2 * h3) (one_ne_zero (α := R))
  · exact ⟨rfl, rfl⟩
  · simp at hw

end HalfPlane

end Published2.StatedSkein.RelatorsSanity
