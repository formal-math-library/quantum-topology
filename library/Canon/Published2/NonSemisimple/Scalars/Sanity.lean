import Canon.CGP.ZInvariant.Sanity
import Canon.Published2.NonSemisimple.Scalars

/-!
# Tests for the normalisation scalars

* `η² r³` is `1` for odd `r` and `2` for even `r`, and `η` is positive, which fixes it.
* `δ = λ Δ₊ = (λ Δ₋)⁻¹`, it has absolute value one, and it is `i` for `r = 2` and for `r = 3`.
* They are the factors of the invariant of the library: for odd `r` the 3-sphere with an unknot and
  the weight `n` has the value `δ ^ n η`.
-/

noncomputable section

namespace Published2.NonSemisimple.ScalarsSanity

open CGP QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory

/-- The scalar `η` is the one with which the library defines the invariant. -/
theorem eta_eq (r : ℕ) : eta r = CGP.eta r :=
  rfl

/-- For odd `r`, `η² = 1 / r³`. -/
theorem eta_sq_of_odd {r : ℕ} (hr : Odd r) : eta r ^ 2 = 1 / (r : ℂ) ^ 3 := by
  have h0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.pos.ne'
  have h := eta_sq_mul hr.pos.ne'
  rw [if_neg (Nat.not_even_iff_odd.2 hr)] at h
  rw [eta_eq, eq_div_iff (pow_ne_zero 3 h0), ← h]
  push_cast
  ring

/-- For even `r`, `η² = 2 / r³`. -/
theorem eta_sq_of_even {r : ℕ} (h0 : r ≠ 0) (hr : Even r) : eta r ^ 2 = 2 / (r : ℂ) ^ 3 := by
  have h0' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
  have h := eta_sq_mul h0
  rw [if_pos hr] at h
  rw [eta_eq, eq_div_iff (pow_ne_zero 3 h0')]
  push_cast at h
  linear_combination 2 * h

/-- The scalar `η` is a positive real number. -/
theorem exists_pos_eta {r : ℕ} (h0 : r ≠ 0) : ∃ x : ℝ, 0 < x ∧ eta r = x := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
  have h : (0 : ℝ) < if Even r then (r : ℝ) / 2 else r := by split_ifs <;> positivity
  exact ⟨1 / (r * √(if Even r then (r : ℝ) / 2 else r)), by positivity, by simp [eta, CGP.eta]⟩

/-- The first description of `δ` in the source. -/
theorem delta_eq_lambda_mul_deltaPlus {r : ℕ} (h4 : ¬ 4 ∣ r) :
    delta r = lambda r * deltaPlus r :=
  (lambda_mul_deltaPlus h4).symm

/-- The second description of `δ` in the source. -/
theorem delta_eq_inv_lambda_mul_deltaMinus {r : ℕ} (h4 : ¬ 4 ∣ r) :
    delta r = (lambda r * deltaMinus r)⁻¹ :=
  (delta_eq_lambda_mul_deltaPlus h4).trans (lambda_mul_deltaPlus_eq_inv h4)

/-- The scalar `δ` has absolute value one. -/
theorem norm_delta (r : ℕ) : ‖delta r‖ = 1 := by
  have h : delta r =
      Complex.exp (((-(3 * Real.pi / (2 * r)) - ((r % 4 : ℕ) + 1) * Real.pi / 4 : ℝ) : ℂ) *
        Complex.I) := by
    rw [delta, qPow, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- At the level `2`, `δ = i`. -/
theorem delta_two : delta 2 = Complex.I :=
  (delta_eq_lambda_mul_deltaPlus (by decide)).trans lambda_mul_deltaPlus_two_eq_I

/-- At the level `3`, `δ = i`. -/
theorem delta_three : delta 3 = Complex.I := by
  rw [delta, qPow, ← Complex.exp_add]
  refine Eq.trans ?_ ((Complex.exp_periodic.sub_eq _).trans Complex.exp_pi_div_two_mul_I)
  congr 1
  push_cast
  ring

/-- At the level `5`, `δ = e^{-4πi/5}`. -/
theorem delta_five : delta 5 = Complex.exp (-(4 * Real.pi * Complex.I / 5)) := by
  rw [delta, qPow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The scalars are the factors of the invariant: for odd `r ≥ 3` the closed decorated 3-sphere with
the unknot coloured `V_0`, the zero class and the weight `n` has the value `δ ^ n η`. -/
theorem isValue_sphere_unknot {r : ℕ} [NeZero r] (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
      (hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ)),
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
        (DecoratedCobordism.sphere Λ hdeg hproj n).IsValue (delta r ^ n * eta r) := by
  obtain ⟨Λ, hdeg, hproj, hΛ, h⟩ :=
    DecoratedCobordism.isValue_sphere_unknot_zero (r := r) hr2 hr n
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨k, hk⟩ := hr
    omega
  exact ⟨Λ, hdeg, hproj, hΛ, by rwa [delta_eq_lambda_mul_deltaPlus h4]⟩

end Published2.NonSemisimple.ScalarsSanity

end
