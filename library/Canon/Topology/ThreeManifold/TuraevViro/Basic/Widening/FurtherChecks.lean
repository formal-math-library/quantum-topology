import Canon.Topology.ThreeManifold.TuraevViro.Basic


noncomputable section

universe u

namespace TuraevViroFurtherChecks

open QuantumGroup TuraevViro

theorem sub_inv_mul_balancedInt_natCast (q : ℂˣ) (n : ℕ) :
    ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q n = (q : ℂ) ^ n - (q : ℂ)⁻¹ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [balancedInt]
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  simp only [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, Finset.mul_sum,
    Units.val_zpow_eq_zpow_val]
  have key : ∀ k ∈ Finset.range n, ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ ((n : ℤ) - 1 - 2 * k) =
      (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    intro k _
    have h1 := zpow_add_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have h2 := zpow_sub_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have e1 : (n : ℤ) - 1 - 2 * k + 1 = n - 2 * k := by ring
    have e2 : (n : ℤ) - 1 - 2 * k - 1 = n - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl key,
    Finset.sum_range_sub' (fun i : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * (i : ℤ)))]
  have e3 : (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) := by ring
  simp only [Nat.cast_zero, mul_zero, sub_zero, e3, zpow_neg, zpow_natCast, inv_pow]

theorem balancedInt_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    {n : ℕ} (hn : 0 < n) (hnr : n < r) : balancedInt q (n : ℤ) ≠ 0 := by
  intro h0
  have hp : IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
    rw [IsTuraevViroRoot, ← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val] at h
    exact h
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have key := sub_inv_mul_balancedInt_natCast q n
  rw [h0, mul_zero, inv_pow] at key
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hx
  have h2n : ((q : ℂ) ^ 2) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have : (q : ℂ) ^ n = ((q : ℂ) ^ n)⁻¹ := by linear_combination -key
    have h1 : (q : ℂ) ^ n * (q : ℂ) ^ n = 1 := by
      calc (q : ℂ) ^ n * (q : ℂ) ^ n = (q : ℂ) ^ n * ((q : ℂ) ^ n)⁻¹ := by rw [← this]
        _ = 1 := mul_inv_cancel₀ hqn
    rw [sq]
    exact h1
  have hdvd := hp.dvd_of_pow_eq_one n h2n
  exact absurd (Nat.le_of_dvd hn hdvd) (by omega)

theorem balancedFactorial_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    {n : ℕ} (hnr : n < r) : balancedFactorial q n ≠ 0 := by
  rw [balancedFactorial, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_range] at hk
  have := balancedInt_ne_zero h (n := k + 1) (by omega) (by omega)
  push_cast at this
  exact this

theorem exists_eq_faceEdge (p : TetrahedronEdge) :
    ∃ a : Fin 4, p = faceEdge a 0 1 ∨ p = faceEdge a 1 2 ∨ p = faceEdge a 0 2 := by
  revert p
  decide

theorem lt_of_isAdmissibleColoring {τ : Type u} (g : TetrahedralGluing τ) {r : ℕ}
    {c : g.Edge → ℕ} (hc : g.IsAdmissibleColoring r c) (e : g.Edge) : c e < r - 1 := by
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, p⟩ := x
    obtain ⟨a, h | h | h⟩ := exists_eq_faceEdge p <;>
      obtain ⟨h₁, h₂, h₃, -⟩ := hc t a <;>
      simp only [levelColors, Finset.mem_range] at h₁ h₂ h₃ <;>
      subst h
    · exact h₁
    · exact h₂
    · exact h₃

theorem finite_setOf_isAdmissibleColoring {τ : Type u} [Finite τ] (g : TetrahedralGluing τ)
    (r : ℕ) : {c : g.Edge → ℕ | g.IsAdmissibleColoring r c}.Finite := by
  have : Finite g.Edge := by unfold TetrahedralGluing.Edge; infer_instance
  refine (Set.Finite.pi (t := fun _ : g.Edge => Set.Iio (r - 1))
    (fun _ => Set.finite_Iio _)).subset ?_
  intro c hc
  exact Set.mem_univ_pi.2 fun e => lt_of_isAdmissibleColoring g hc e

theorem faceWeight_ne_zero {τ : Type u} (g : TetrahedralGluing τ) {r : ℕ} {q : ℂˣ}
    (hq : IsTuraevViroRoot r q) {c : g.Edge → ℕ} (hc : g.IsAdmissibleColoring r c) (t : τ)
    (a : Fin 4) : g.faceWeight q c t a ≠ 0 := by
  obtain ⟨hi, hj, hk, h₁, h₂, h₃, -, hle⟩ := hc t a
  simp only [levelColors, Finset.mem_range] at hi hj hk
  simp only [TetrahedralGluing.faceWeight, trihedralCoefficient]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_))
    (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) <;>
    exact balancedFactorial_ne_zero hq (by omega)

theorem finprod_faceWeight_ne_zero {τ : Type u} [Finite τ] (g : TetrahedralGluing τ) {r : ℕ}
    {q : ℂˣ} (hq : IsTuraevViroRoot r q) {c : g.Edge → ℕ} (hc : g.IsAdmissibleColoring r c) :
    ∏ᶠ f : g.Face, g.faceWeight q c f.out.1 f.out.2 ≠ 0 := by
  have : Finite g.Face := by unfold TetrahedralGluing.Face; infer_instance
  have : Fintype g.Face := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype, Finset.prod_ne_zero_iff]
  exact fun f _ => faceWeight_ne_zero g hq hc _ _

theorem partiallyIdeal_admissible_finite_and_faceWeight_ne_zero {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (τ : PartiallyIdealTriangulation M) {r : ℕ} {q : ℂˣ} (hq : IsTuraevViroRoot r q) :
    {c : τ.gluing.toTetrahedralGluing.Edge → ℕ |
        τ.gluing.toTetrahedralGluing.IsAdmissibleColoring r c}.Finite ∧
      ∀ c : τ.gluing.toTetrahedralGluing.Edge → ℕ,
        τ.gluing.toTetrahedralGluing.IsAdmissibleColoring r c →
          (∀ t a, τ.gluing.toTetrahedralGluing.faceWeight q c t a ≠ 0) ∧
            ∏ᶠ f : τ.gluing.toTetrahedralGluing.Face,
              τ.gluing.toTetrahedralGluing.faceWeight q c f.out.1 f.out.2 ≠ 0 := by
  have := τ.gluing.finite
  exact ⟨finite_setOf_isAdmissibleColoring _ r, fun c hc =>
    ⟨faceWeight_ne_zero _ hq hc, finprod_faceWeight_ne_zero _ hq hc⟩⟩

theorem eta_eq_or_eq_neg_printed (r : ℕ) (A : ℂˣ) (s : ℂ) (hs : s ^ 2 = -(2 * (r : ℂ))) :
    eta r (A ^ 2) = ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) / s ∨
      eta r (A ^ 2) = -(((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) / s) := by
  have ht : (Complex.I * (Real.sqrt (2 * r) : ℂ)) ^ 2 = -(2 * (r : ℂ)) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hnum : ((↑(A ^ 2) : ℂ) - ↑(A ^ 2)⁻¹) = (A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans ht.symm) with h | h
  · left
    rw [eta, hnum, h]
  · right
    rw [eta, hnum, h, div_neg, neg_neg]

theorem cpow_half_neg_two_mul (r : ℕ) :
    (-(2 * (r : ℂ))) ^ (1 / 2 : ℂ) = Complex.I * (Real.sqrt (2 * r) : ℂ) := by
  have hx : (-(2 * (r : ℝ)) : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have h1 : (-(2 * (r : ℂ))) = ((-(2 * (r : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (-((-(2 * (r : ℝ)) : ℝ) : ℂ)) = ((2 * (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have h3 : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    have e : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [e]
    exact Complex.exp_pi_div_two_mul_I
  have h4 : ((2 * (r : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * r) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [h1, Complex.ofReal_cpow_of_nonpos hx, h2, h3, h4, mul_comm]

theorem eta_eq_printed_principal (r : ℕ) (A : ℂˣ) :
    eta r (A ^ 2) = ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) / (-(2 * (r : ℂ))) ^ (1 / 2 : ℂ) := by
  rw [cpow_half_neg_two_mul, eta, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]

end TuraevViroFurtherChecks
