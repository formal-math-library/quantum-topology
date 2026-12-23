import Canon.Knot.ConwayMutation.Sanity
import Canon.Published3.Knot.MutationDirections

/-!
# Tests of the orientation of a mutant

* A mutation of oriented links is a mutation of the sets of points with directions that fit.
* The model link with a half turn about the vertical axis: the mutation has directions that fit;
  they do not fit when the mutant is reversed, nor when a circle in the ball keeps its direction.
-/

namespace Published3.MutationDirectionsTests

open scoped Manifold ContDiff
open Metric Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}

/-- A link has a direction everywhere. -/
theorem velocity_ne_zero (L : Link (𝓡 3) M n) (i : Fin n) (t : ℝ) : L.velocity i t ≠ 0 :=
  fun h => L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h)

/-- Multiplication by a sign. -/
theorem units_smul_eq (ε : ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) : ε • v = ((ε : ℤ) : ℝ) • v := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- Property. A mutation of oriented links is a mutation of their sets of points for which the
directions fit. -/
theorem isMutationAlong_iff : L.IsMutationAlong L' φ a ↔
    ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
    (∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) ∧
    (∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 3), |‖x‖ - 1| < δ →
      (φ x ∈ L.carrier ↔ ∃ p ∈ mutationPoints, x = ‖x‖ • p)) ∧
    (∀ q ∉ φ '' ball 0 1, (q ∈ L'.carrier ↔ q ∈ L.carrier)) ∧
    (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (φ (halfTurn a x) ∈ L'.carrier ↔ φ x ∈ L.carrier)) ∧
    HasMutationDirections L L' φ a := by
  constructor
  · refine fun h => ⟨h.contMDiff, h.injective, h.mfderiv_injective, h.radial, h.carrier_outside,
      h.carrier_inside, fun i t j s e hq => ?_, ?_⟩
    · obtain ⟨c, hc, hv⟩ := h.direction_outside i t j s e hq
      rw [hv]
      exact SameRay.sameRay_pos_smul_right _ hc
    · obtain ⟨ε, hε⟩ := h.direction_inside
      refine ⟨ε, fun x hx i t j s w hi hj hw => ?_⟩
      obtain ⟨c, hc, hv⟩ := hε x hx i t j s w hi hj hw
      rw [hv, mul_comm, mul_smul]
      refine (units_smul_eq ε _).symm ▸ SameRay.sameRay_pos_smul_right _ hc
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, ε, hε⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun i t j s e hq => ?_, ε, fun x hx i t j s w hi hj hw => ?_⟩
    · obtain ⟨c, hc, hv⟩ := (h7 i t j s e hq).exists_pos_left (velocity_ne_zero L i t)
        (velocity_ne_zero L' j s)
      exact ⟨c, hc, hv.symm⟩
    · have hw0 : w ≠ 0 := by
        rintro rfl
        exact velocity_ne_zero L i t (hw.symm.trans (map_zero _))
      have hD : mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x) (halfTurn a w) ≠ 0 := by
        intro h0
        have h8 : halfTurn a w = 0 := h3 _ (h0.trans (map_zero _).symm)
        exact hw0 (norm_eq_zero.1 (by rw [← ConwayMutationTests.norm_halfTurn a w, h8, norm_zero]))
      obtain ⟨c, hc, hv⟩ := (hε x hx i t j s w hi hj hw).exists_pos_left
        ((smul_ne_zero_iff_ne ε).2 hD) (velocity_ne_zero L' j s)
      refine ⟨c, hc, hv.symm.trans ?_⟩
      rw [mul_comm, mul_smul]
      exact congrArg (c • ·) (units_smul_eq ε _)

open MutationModel

/-- Value. The model link and its mutation about the vertical axis have directions that fit. -/
theorem hasMutationDirections_model :
    HasMutationDirections (link false false false) (link true true false) chart 2 :=
  (isMutationAlong_iff.1 (ConwayMutationTests.model_isMutationAlong false false)).2.2.2.2.2.2

/-- Non-example. The directions do not fit when the mutant is reversed, as the part outside the ball
keeps its direction. -/
theorem not_hasMutationDirections_reverse :
    ¬ HasMutationDirections (link false false false) (link true true false).reverse chart 2 := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
    isMutationAlong_iff.1 (ConwayMutationTests.model_isMutationAlong false false)
  refine ConwayMutationTests.not_isMutationAlong_reverse
    (ConwayMutationTests.model_isMutationAlong false false) 2 (isMutationAlong_iff.2
      ⟨h1, h2, h3, h4, fun q hq => ?_, fun x hx => ?_, h⟩)
  · rw [Link.carrier_reverse]
    exact h5 q hq
  · rw [Link.carrier_reverse]
    exact h6 x hx

/-- The direction of the circle of the model link does not change its points. -/
theorem carrier_link (η σ σ' τ : Bool) : (link η σ τ).carrier = (link η σ' τ).carrier := by
  have key : ∀ σ σ' : Bool, (link η σ τ).carrier ⊆ (link η σ' τ).carrier := by
    intro σ σ' q hq
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range] at hq ⊢
    obtain ⟨i, t, rfl⟩ := hq
    refine ⟨i, if i = 2 ∧ σ ≠ σ' then -t else t, Subtype.ext ?_⟩
    rw [coe_link, coe_link]
    fin_cases i <;> cases σ <;> cases σ' <;> simp [curve, vec, coef, sgn]
  exact (key σ σ').antisymm (key σ' σ)

/-- Non-example. The directions do not fit when the circle in the ball keeps its direction while the
two strands are reversed: one sign serves for the whole ball. -/
theorem not_hasMutationDirections_circle_kept :
    ¬ HasMutationDirections (link false false false) (link true false false) chart 2 := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
    isMutationAlong_iff.1 (ConwayMutationTests.model_isMutationAlong false false)
  refine ConwayMutationTests.not_isMutationAlong_circle_kept (isMutationAlong_iff.2
    ⟨h1, h2, h3, h4, fun q hq => ?_, fun x hx => ?_, h⟩)
  · rw [carrier_link true false true]
    exact h5 q hq
  · rw [carrier_link true false true]
    exact h6 x hx

end Published3.MutationDirectionsTests
