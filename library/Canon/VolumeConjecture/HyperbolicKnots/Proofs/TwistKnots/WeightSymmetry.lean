import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.TwistSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.QIdentities

/-!
# The symmetry of the weights of the twist knots

The sum of the weights over the inner colours is invariant under `c ↦ N - 1 - c`, by the q-binomial
theorem and Parseval's identity for the cyclic group.  So its sum against an odd function vanishes.

## Main results

* `KashaevVolumeConjecture.TwistKnots.sum_norm_sq_eq`: Parseval's identity.
* `KashaevVolumeConjecture.TwistKnots.sum_colourWeight_reflect`: the symmetry.
* `KashaevVolumeConjecture.TwistKnots.sum_colourWeight_mul_twistPhase`: the vanishing sum.
-/

noncomputable section

open Complex Finset
open WRT.FigureEightAsymptotics (sineProduct)
open scoped Real ComplexConjugate

namespace KashaevVolumeConjecture.TwistKnots

variable {N c i : ℕ} {q : ℂ}

/-- **Parseval's identity** for a polynomial of degree below `N` at the `N`-th roots of unity. -/
theorem sum_norm_sq_eq (hN : 0 < N) (hq : IsPrimitiveRoot q N) {M : ℕ} (hM : M ≤ N) (ψ : ℕ → ℂ) :
    ∑ i ∈ range N, ‖∑ a ∈ range M, ψ a * (q ^ i) ^ a‖ ^ 2 = N * ∑ a ∈ range M, ‖ψ a‖ ^ 2 := by
  have hq1 : ‖q‖ = 1 := hq.norm'_eq_one hN.ne'
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hconj : conj q = q⁻¹ := by rw [Complex.inv_eq_conj hq1]
  have key : ∀ a ∈ range M, ∀ b ∈ range M, ∑ i ∈ range N, (q ^ i) ^ a * conj ((q ^ i) ^ b) =
      if a = b then (N : ℂ) else 0 := fun a ha b hb => by
    have e : ∀ i, (q ^ i) ^ a * conj ((q ^ i) ^ b) = (q ^ a * (q ^ b)⁻¹) ^ i := fun i => by
      rw [map_pow, map_pow, hconj, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_mul, mul_comm i a, mul_comm i b]
    rw [sum_congr rfl fun i _ => e i]
    split_ifs with h
    · subst h
      simp [mul_inv_cancel₀ (pow_ne_zero a hq0)]
    · have hne : q ^ a * (q ^ b)⁻¹ ≠ 1 := fun h1 => h (hq.pow_inj
        (lt_of_lt_of_le (mem_range.1 ha) hM) (lt_of_lt_of_le (mem_range.1 hb) hM)
        (by rwa [mul_inv_eq_one₀ (pow_ne_zero b hq0)] at h1))
      rw [geom_sum_eq hne, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul,
        pow_mul, hq.pow_eq_one]
      simp
  have h : ∑ i ∈ range N, ((‖∑ a ∈ range M, ψ a * (q ^ i) ^ a‖ ^ 2 : ℝ) : ℂ) =
      N * ∑ a ∈ range M, ((‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, sum_mul_sum, map_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    have e : ∀ b ∈ range M, ∑ i ∈ range N, ψ a * (q ^ i) ^ a * (conj (ψ b) * conj ((q ^ i) ^ b)) =
        ψ a * conj (ψ b) * if a = b then (N : ℂ) else 0 := fun b hb => by
      rw [← key a ha b hb, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl e]
    simp only [mul_ite, mul_zero, sum_ite_eq, ha, if_true]
    ring
  exact_mod_cast h

/-- The moduli of the factors `1 - q ^ m`. -/
theorem norm_one_sub_root_pow (N m : ℕ) :
    ‖1 - cexp (2 * π * I / N) ^ m‖ = |2 * Real.sin (π * m / N)| := by
  rw [← Complex.exp_nat_mul, norm_sub_rev,
    show (m : ℂ) * (2 * π * I / N) = I * ((2 * π * m / N : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  congr 3
  ring

/-- The moduli of the symbols `(q)ₙ`. -/
theorem norm_qPochhammer (hN : 0 < N) (n : ℕ) :
    ‖Canon.qPochhammer (cexp (2 * π * I / N)) n‖ = |sineProduct (2 * N) n| := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [Canon.qPochhammer, norm_prod, sineProduct, abs_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [norm_one_sub_root_pow]
  congr 3
  push_cast
  field_simp

/-- The product of reflected factors. -/
theorem sineProduct_mul_reflect (hc : c < N) :
    sineProduct (2 * N) c * sineProduct (2 * N) (N - 1 - c) = N := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hπ := Real.pi_pos
  have h1 := WRT.FigureEightAsymptotics.factor_lattice (r := 2 * N) (a := c) (by omega)
  have h2 := WRT.FigureEightAsymptotics.factor_lattice (r := 2 * N) (a := N - 1 - c) (by omega)
  have hcast : ((N - 1 - c : ℕ) : ℂ) = N - 1 - c := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hc' : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
  have hre : (π * (2 * c + 1) / ((2 * N : ℕ) : ℂ)).re = π * (2 * c + 1) / (2 * N) := by
    rw [← ofReal_re (π * (2 * c + 1) / (2 * N))]
    push_cast
    rfl
  have h3 := WRT.FigureEightAsymptotics.factor_mul_factor_pi_sub (r := 2 * N) (by omega)
    (α := π * (2 * c + 1) / ((2 * N : ℕ) : ℂ)) (by rw [hre]; positivity) (by
      rw [hre, div_lt_iff₀ (by linarith)]
      nlinarith)
  rw [show (π : ℂ) - π * (2 * c + 1) / ((2 * N : ℕ) : ℂ) =
      π * (2 * (N - 1 - c : ℕ) + 1) / ((2 * N : ℕ) : ℂ) by
    rw [hcast]
    push_cast
    field_simp
    ring, h1, h2, ← ofReal_mul, ← mul_inv,
    show ((2 : ℂ) / ((2 * N : ℕ) : ℂ)) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; field_simp] at h3
  exact inv_injective (ofReal_injective h3)

/-- The sum of squares of quotients, by the q-binomial theorem. -/
theorem sum_sq_sineProduct (hc : c < N) :
    ∑ i ∈ range N,
        (sineProduct (2 * N) (i + c) / (sineProduct (2 * N) i * sineProduct (2 * N) c)) ^ 2 =
      N * ∑ a ∈ range (c + 1), ((sineProduct (2 * N) a * sineProduct (2 * N) (c - a)) ^ 2)⁻¹ := by
  have hN : 0 < N := by omega
  have hq := Complex.isPrimitiveRoot_exp N hN.ne'
  set q : ℂ := cexp (2 * π * I / N) with hqdef
  have h := sum_norm_sq_eq hN hq (M := c + 1) (by omega) fun a =>
    (-1) ^ a * q ^ a.choose 2 * q ^ a / (Canon.qPochhammer q a * Canon.qPochhammer q (c - a))
  have hq1 : ‖q‖ = 1 := hq.norm'_eq_one hN.ne'
  have hL : ∀ i ∈ range N, ‖∑ a ∈ range (c + 1), (-1) ^ a * q ^ a.choose 2 * q ^ a /
      (Canon.qPochhammer q a * Canon.qPochhammer q (c - a)) * (q ^ i) ^ a‖ ^ 2 =
        (sineProduct (2 * N) (i + c) / (sineProduct (2 * N) i * sineProduct (2 * N) c)) ^ 2 :=
    fun i hi => by
      have h1 := VolumeConjecture.Expansion.sum_div_qPochhammer_eq_quotient hq hc (mem_range.1 hi)
      have h2 : ∑ a ∈ range (c + 1), (-1) ^ a * q ^ a.choose 2 * q ^ a /
          (Canon.qPochhammer q a * Canon.qPochhammer q (c - a)) * (q ^ i) ^ a =
            Canon.qPochhammer q (i + c) / (Canon.qPochhammer q i * Canon.qPochhammer q c) := by
        rw [← h1]
        refine sum_congr rfl fun a _ => ?_
        rw [pow_succ q i, mul_pow]
        ring
      rw [h2, norm_div, norm_mul, norm_qPochhammer hN, norm_qPochhammer hN, norm_qPochhammer hN,
        ← abs_mul, ← abs_div, sq_abs]
  have hR : ∀ a ∈ range (c + 1), ‖(-1) ^ a * q ^ a.choose 2 * q ^ a /
      (Canon.qPochhammer q a * Canon.qPochhammer q (c - a))‖ ^ 2 =
        ((sineProduct (2 * N) a * sineProduct (2 * N) (c - a)) ^ 2)⁻¹ := fun a _ => by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hq1, norm_neg,
      norm_one, norm_qPochhammer hN, norm_qPochhammer hN, ← abs_mul, div_pow, sq_abs]
    simp
  rw [sum_congr rfl hL, sum_congr rfl hR] at h
  exact h

/-- **The symmetry of the weights.** -/
theorem sum_colourWeight_reflect (hc : c < N) :
    ∑ i ∈ range (N - c), colourWeight N c i (N - 1 - c - i) =
      ∑ i ∈ range (N - (N - 1 - c)), colourWeight N (N - 1 - c) i (N - 1 - (N - 1 - c) - i) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hS := sineProduct_pos hc
  have h := sum_sq_sineProduct hc
  -- the terms of the left side
  have hL : ∀ i ∈ range (N - c), colourWeight N c i (N - 1 - c - i) =
      sineProduct (2 * N) c / (N : ℝ) ^ 2 *
        (sineProduct (2 * N) (i + c) / (sineProduct (2 * N) i * sineProduct (2 * N) c)) ^ 2 :=
    fun i hi => by
      have hi' := mem_range.1 hi
      have h1 := sineProduct_mul_reflect (N := N) (c := i + c) (by omega)
      have h2 := sineProduct_pos (N := N) (k := i + c) (by omega)
      have h3 := sineProduct_pos (N := N) (k := i) (by omega)
      have h4 := sineProduct_pos (N := N) (k := N - 1 - (i + c)) (by omega)
      rw [colourWeight, show N - 1 - c - i = N - 1 - (i + c) by omega, ← h1]
      field_simp
  -- the terms beyond the range vanish
  have hzero : ∑ i ∈ range (N - c), (sineProduct (2 * N) (i + c) /
      (sineProduct (2 * N) i * sineProduct (2 * N) c)) ^ 2 = ∑ i ∈ range N,
        (sineProduct (2 * N) (i + c) / (sineProduct (2 * N) i * sineProduct (2 * N) c)) ^ 2 := by
    refine sum_subset (range_mono (Nat.sub_le N c)) fun i hi hi' => ?_
    have h0 : sineProduct (2 * N) (i + c) = 0 := by
      rw [mem_range] at hi hi'
      refine prod_eq_zero (i := N - 1) (mem_range.2 (by omega)) ?_
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [sub_add_cancel, show 2 * π * (N : ℝ) / (2 * N) = π by field_simp, Real.sin_pi, mul_zero]
    rw [h0]
    simp
  have hR : ∀ a ∈ range (c + 1), colourWeight N (N - 1 - c) a (N - 1 - (N - 1 - c) - a) =
      sineProduct (2 * N) c / N * ((sineProduct (2 * N) a * sineProduct (2 * N) (c - a)) ^ 2)⁻¹ :=
    fun a _ => by
      rw [colourWeight, show N - 1 - (N - 1 - c) - a = c - a by omega, mul_inv,
        ← sineProduct_mul_reflect hc]
      have := sineProduct_pos (N := N) (k := N - 1 - c) (by omega)
      field_simp
  rw [sum_congr rfl hL, ← mul_sum, hzero, h, show N - (N - 1 - c) = c + 1 by omega,
    sum_congr rfl hR, ← mul_sum]
  field_simp

/-- **The vanishing sum.** -/
theorem sum_colourWeight_mul_twistPhase (B : ℝ) (N : ℕ) :
    ∑ c ∈ range N, ∑ i ∈ range (N - c),
      colourWeight N c i (N - 1 - c - i) * twistPhase B N (colour N c) = 0 := by
  set g : ℕ → ℂ := fun c => ∑ i ∈ range (N - c),
    colourWeight N c i (N - 1 - c - i) * twistPhase B N (colour N c) with hg
  have h : ∀ c ∈ range N, g (N - 1 - c) = -g c := fun c hc => by
    have hc' := mem_range.1 hc
    simp only [hg]
    rw [← sum_mul, ← sum_mul, ← ofReal_sum, ← ofReal_sum, ← sum_colourWeight_reflect hc',
      colour_reflect hc', ofReal_neg, twistPhase_neg, mul_neg]
  have h1 := sum_range_reflect g N
  rw [sum_congr rfl h, sum_neg_distrib] at h1
  exact self_eq_neg.1 h1.symm

end KashaevVolumeConjecture.TwistKnots
