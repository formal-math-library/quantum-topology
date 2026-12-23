import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Lemmas.Jacobi.Wheeling.WheelsSeries
import Canon.Published2.WheelsLogarithm

/-!
# Tests for the logarithm of the wheels element

The exponential of the series is the wheels element and the exponential of its operator is the
wheeling map. The operator is computed on two struts.
-/

noncomputable section

namespace Published2.WheelsLogarithm.Sanity

open Jacobi GradedCompletion TangleSpace

variable (k : Type*) [Field k] [CharZero k]

/-! ### The series -/

/-- The term of degree `m`. -/
theorem component_series (m : ℕ) :
    component _ m (series k) = algebraMap ℚ k (modifiedBernoulli m) • wheel k m :=
  component_mk ..

/-- The exponential of the series is the wheels element. -/
theorem exp_series : exp (series k) = wheelsElement k :=
  congrArg exp (GradedCompletion.ext fun m => (component_series k m).trans
    (PowerSeries.coeff_mk m fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m).symm)

/-- The series is the logarithm of the wheels element. -/
theorem log_wheelsElement : log (wheelsElement k) = series k := by
  rw [← exp_series, log_exp]
  rw [component_series, modifiedBernoulli_zero, map_zero, zero_smul]

/-- The first terms: `w₂ / 48` in degree two, which is not zero, nothing in degree three, and
`- w₄ / 5760` in degree four. -/
theorem component_series_small :
    component _ 2 (series ℚ) = (1 / 48 : ℚ) • wheel ℚ 2 ∧ component _ 2 (series ℚ) ≠ 0 ∧
      component _ 3 (series ℚ) = 0 ∧ component _ 4 (series ℚ) = (-1 / 5760 : ℚ) • wheel ℚ 4 := by
  rw [component_series, component_series, component_series, modifiedBernoulli_two,
    modifiedBernoulli_four, modifiedBernoulli_of_odd (by decide : Odd 3), map_zero, zero_smul]
  exact ⟨rfl, smul_ne_zero (by norm_num) (WheelSanity.wheel_two_ne_zero ℚ), rfl, rfl⟩

/-! ### The operator -/

variable {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- On diagrams with at most `n` legs at `s` the sum stops at the wheel with `n` spokes. -/
theorem operator_apply {n : ℕ} {x : TangleSpace k κ} (hx : x ∈ legsLE k κ s n) :
    operator k s hs x = ∑ m ∈ Finset.range (n + 1),
      algebraMap ℚ k (modifiedBernoulli m) • diffOp k s hs (wheel k m) x := by
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  by_contra h
  have hw : wheel k m ∈ OpenSpace.balancedPart k m :=
    Submodule.subset_span ⟨wheelDiagram m, Fintype.card_fin m, Fintype.card_fin m, rfl⟩
  exact hm ((congrArg _ (diffOp_apply_eq_zero_of_mem_legsLE k s hs hw hx (by simpa using h))).trans
    (smul_zero _))

/-- The exponential of the operator is the wheeling map: on the diagrams with at most `n` legs at
`s` the powers with exponents above `n` vanish. -/
theorem wheelingMap_eq_exp {n : ℕ} {x : TangleSpace k κ} (hx : x ∈ legsLE k κ s n) :
    wheelingMap k s hs x =
      ∑ j ∈ Finset.range (n + 1), (j.factorial : k)⁻¹ • (operator k s hs ^ j) x := by
  have h : ∀ y ∈ legsLE k κ s n, operator k s hs y ∈ legsLE k κ s n := fun y hy => by
    rw [operator_apply k s hs hy]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have hm : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
    refine legsLE_mono k κ s (Nat.sub_le n m)
      (diffOp_apply_mem_legsLE k s hs (WheelSanity.wheel_mem_balancedPart k m) ?_)
    rwa [Nat.sub_add_cancel hm]
  rw [wheelingMap_eq_sum_pow k s hs hx]
  refine Finset.sum_congr rfl fun j hj => congrArg _ ?_
  clear hj
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih (h x hx),
      operator_apply k s hs hx]
    simp

/-- The operator kills the diagrams with at most one leg at `s`. -/
theorem operator_eq_zero {x : TangleSpace k κ} (hx : x ∈ legsLE k κ s 1) :
    operator k s hs x = 0 := by
  rw [operator_apply k s hs hx]
  simp [Finset.sum_range_succ, modifiedBernoulli_zero, modifiedBernoulli_one]

/-- Two struts go to a multiple of the wheel with two spokes: the wheel can be glued to them in
eight ways, and `8 / 48 = 1 / 6`. -/
theorem operator_parallelChords :
    operator ℚ () (Or.inl rfl)
      (of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.parallelChords) =
      (1 / 6 : ℚ) • wheel ℚ 2 := by
  rw [operator_apply ℚ () (Or.inl rfl)
    (of_mem_legsLE ℚ _ () SmallDiagram.parallelChords (n := 4) le_rfl)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, modifiedBernoulli_zero,
    modifiedBernoulli_one, modifiedBernoulli_two, modifiedBernoulli_of_odd (by decide : Odd 3),
    map_zero, zero_smul, zero_add, add_zero, diffOp_wheel_two_of_parallelChords,
    diffOp_wheel_of_eq_zero (by norm_num : 0 < 4) SmallDiagram.parallelChords le_rfl, smul_zero,
    smul_smul]
  norm_num

end Published2.WheelsLogarithm.Sanity

end
