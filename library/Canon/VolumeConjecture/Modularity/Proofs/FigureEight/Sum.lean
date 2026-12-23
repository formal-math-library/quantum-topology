/-
The value of the figure-eight knot at a cusp as a sum over blocks.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.Block

/-!
# The value of the figure-eight knot at a cusp

The value at `γ x` is a sum of `N = M q` non-negative summands, `q` the denominator of `x`.  Up to
an error smaller than every power of `1/M` times the growth it is the sum of the middles of the
`q` blocks, each weighted by a summand of the value at `x`: near the ends of a block a summand
exceeds one inside it by at most `4` to the distance.

## Main results

* `exists_value_cusp_expansion`: the expansion of the quotient of the values at `γ x` and `x`.
-/

noncomputable section

open Finset Real

namespace VolumeConjecture.ModularityAux.FigureEight

open Canon (qPochhammer)
open FigureEightExpansion (rate rate_pos)

variable {a b e : ℤ} {c : ℕ} {M δ : ℝ} {x : ℚ} {N : ℕ}

/-- The value of the figure-eight knot at a root `z` of order `N`. -/
def value (N : ℕ) (z : ℂ) : ℝ := ∑ r ∈ range N, ‖qPochhammer z r‖ ^ 2

/-- A summand, at `ω = cuspRoot a c M`. -/
def summand (a : ℤ) (c : ℕ) (M : ℝ) (r : ℕ) : ℝ := ‖qPochhammer (cuspRoot a c M) r‖ ^ 2

/-- The root `exp (-2 π i x)`. -/
def movedRoot (x : ℚ) : ℂ := Complex.exp (-(2 * π * Complex.I * (x : ℂ)))

/-- The condition on an index to be in the middle of its block. -/
def InMiddle (M δ : ℝ) (r : ℕ) : Prop :=
  δ ≤ (r : ℝ) / M - ⌊(r : ℝ) / M⌋₊ ∧ (r : ℝ) / M - ⌊(r : ℝ) / M⌋₊ ≤ 1 - δ

/-- The value is at least one. -/
theorem one_le_value (hN : 0 < N) (z : ℂ) : 1 ≤ value N z := by
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun r => ‖qPochhammer z r‖ ^ 2)
    (fun r _ => sq_nonneg _) (mem_range.2 hN))
  simp [qPochhammer]

/-- A q-Pochhammer product on the unit circle grows by at most two at each step. -/
theorem norm_qPochhammer_add_le {z : ℂ} (hz : ‖z‖ = 1) (r n : ℕ) :
    ‖qPochhammer z (r + n)‖ ^ 2 ≤ 4 ^ n * ‖qPochhammer z r‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer, ← add_assoc, prod_range_succ, ← qPochhammer, norm_mul, mul_pow, mul_comm,
      pow_succ' (4 : ℝ), mul_assoc]
    refine mul_le_mul ?_ ih (sq_nonneg _) (by norm_num)
    calc ‖1 - z ^ (r + n + 1)‖ ^ 2 ≤ (1 + 1) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
          rw [norm_one, norm_pow, hz, one_pow]
      _ = 4 := by norm_num

/-- The cusp root is on the unit circle. -/
theorem norm_cuspRoot (a : ℤ) (c : ℕ) (M : ℝ) : ‖cuspRoot a c M‖ = 1 := by
  rw [cuspRoot, show 2 * (π : ℂ) * Complex.I * (1 / (c * M) - a / c) =
    ((2 * π * (1 / (c * M) - a / c) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The moved root is on the unit circle. -/
theorem norm_movedRoot (x : ℚ) : ‖movedRoot x‖ = 1 := by
  rw [movedRoot, show -(2 * (π : ℂ) * Complex.I * (x : ℂ)) =
    ((-(2 * π * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

open Classical in
/-- The indices in the middle of their block fall into the middles of the blocks. -/
theorem sum_inMiddle (hM : 0 < M) (hδ : 0 < δ) (hδ' : δ ≤ 1) {q : ℕ} (hN : (N : ℝ) = M * q)
    (f : ℕ → ℝ) :
    ∑ r ∈ (range N).filter (InMiddle M δ), f r = ∑ L ∈ range q, ∑ r ∈ blockRange M L δ, f r := by
  have hmaps : ∀ r ∈ (range N).filter (InMiddle M δ), ⌊(r : ℝ) / M⌋₊ ∈ range q := fun r hr => by
    rw [mem_range, Nat.floor_lt (by positivity), div_lt_iff₀ hM, mul_comm, ← hN]
    exact_mod_cast mem_range.1 (mem_filter.1 hr).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun L hL => sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_filter, mem_blockRange hM hδ', InMiddle]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, h3⟩
    rw [h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hfl : ⌊(r : ℝ) / M⌋₊ = L :=
      (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
    refine ⟨⟨?_, by rw [hfl]; exact ⟨h1, h2⟩⟩, hfl⟩
    have h3 : (r : ℝ) < N := by
      rw [hN, mul_comm, ← div_lt_iff₀ hM]
      have : (L : ℝ) + 1 ≤ q := by exact_mod_cast mem_range.1 hL
      linarith
    exact mem_range.2 (by exact_mod_cast h3)

/-- On the middle of a block a summand is the weight of the block times `exp G`. -/
theorem summand_eq (hc : 0 < c) (hdet : a * e - b * c = 1) (hMx : M = c * x + e) (hM : 1 ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hne : ∀ j, 1 ≤ j → j < N → cuspRoot a c M ^ j ≠ 1) {L r : ℕ} (hr : r ∈ blockRange M L δ)
    (hrN : r < N) :
    summand a c M r = ‖qPochhammer (movedRoot x) L‖ ^ 2 *
      Real.exp (exponent c e M (r - e * L) ((r : ℝ) / M - L)) := by
  obtain ⟨h1, h2⟩ := (mem_blockRange (by linarith) hδ').1 hr
  have hfl : ⌊(r : ℝ) / M⌋₊ = L :=
    (Nat.floor_eq_iff (div_nonneg r.cast_nonneg (by linarith))).2 ⟨by linarith, by linarith⟩
  have h := norm_qPochhammer_sq_eq (x := (x : ℝ)) hc hdet hMx hM (r := r) fun j hj =>
    hne j (mem_Icc.1 hj).1 ((mem_Icc.1 hj).2.trans_lt hrN)
  rw [hfl] at h
  rw [summand, h, movedRoot]
  push_cast
  rfl

open Classical in
/-- The value at the cusp is the weighted sum of the middles of the blocks, and the rest. -/
theorem value_cusp_eq (hc : 0 < c) (hdet : a * e - b * c = 1) (hMx : M = c * x + e) (hM : 1 ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : (N : ℝ) = M * x.den)
    (hne : ∀ j, 1 ≤ j → j < N → cuspRoot a c M ^ j ≠ 1) :
    value N (cuspRoot a c M) =
      (∑ L ∈ range x.den, ‖qPochhammer (movedRoot x) L‖ ^ 2 * blockSum c e M δ L) +
        ∑ r ∈ (range N).filter (fun r => ¬InMiddle M δ r), summand a c M r := by
  rw [value, ← sum_filter_add_sum_filter_not (range N) (InMiddle M δ),
    sum_inMiddle (one_pos.trans_le hM) hδ hδ' hN]
  refine congrArg₂ _ (sum_congr rfl fun L hL => ?_) rfl
  rw [blockSum, mul_sum]
  refine sum_congr rfl fun r hr => summand_eq hc hdet hMx hM hδ hδ' hne hr ?_
  obtain ⟨-, h2⟩ := (mem_blockRange (by linarith) hδ').1 hr
  have h3 : (r : ℝ) < N := by
    rw [hN, mul_comm, ← div_lt_iff₀ (by linarith)]
    have : (L : ℝ) + 1 ≤ x.den := by exact_mod_cast mem_range.1 hL
    linarith
  exact_mod_cast h3

/-- An exponentially small factor is below every power. -/
theorem mul_exp_neg_le {u : ℝ} (hu : 0 < u) (hM : 1 ≤ M) (m : ℕ) :
    √M * Real.exp (-(u * M)) ≤ ((m + 1).factorial / u ^ (m + 1)) * M⁻¹ ^ m := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hp := Real.pow_div_factorial_le_exp (u * M) (by positivity) (m + 1)
  calc √M * Real.exp (-(u * M)) ≤ M * ((u * M) ^ (m + 1) / (m + 1).factorial)⁻¹ := by
        rw [Real.exp_neg]
        refine mul_le_mul (Real.sqrt_le_iff.2 ⟨hM0.le, by nlinarith⟩)
          (inv_anti₀ (by positivity) hp) (by positivity) hM0.le
    _ = _ := by
        rw [inv_div, mul_pow, inv_pow, pow_succ M m]
        field_simp

open Classical in
/-- The summands off the middles of the blocks are negligible. -/
theorem exists_rest_le (hc : 0 < c) (e : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 24 ∧ ∀ D m : ℕ, ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ (a b : ℤ) (x : ℚ) (N : ℕ), a * e - b * c = 1 → M = c * x + e → x.den ≤ D →
        (N : ℝ) = M * x.den → (∀ j, 1 ≤ j → j < N → cuspRoot a c M ^ j ≠ 1) →
        ∑ r ∈ (range N).filter (fun r => ¬InMiddle M δ r), summand a c M r ≤
          C * growth c M * M⁻¹ ^ m := by
  obtain ⟨κ, hκ, hph⟩ := exists_phase_le
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hrate := rate_pos
  set ε := min (κ / 288) (rate / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  set δ := min (1 / 24) (ε / (4 * c * Real.log 4)) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 24 := min_le_left _ _
  have hδl : 4 * δ * Real.log 4 ≤ ε / c := by
    have h : δ ≤ ε / (4 * c * Real.log 4) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h ⊢
    linarith
  refine ⟨δ, hδ, hδ', fun D m => ?_⟩
  obtain ⟨C₁, M₁, hM₁, hexp⟩ := exists_abs_exponent_sub_le hc e hδ 0
  obtain ⟨B, hB0, hB⟩ := exists_amplitudeTower_bound (δ := δ) hc e hδ 0
  set A := (4 : ℝ) ^ D * Real.exp (|C₁| + B) + 1 with hA
  refine ⟨(D : ℝ) * (4 * A) * ((m + 1).factorial / (ε / (2 * c)) ^ (m + 1)),
    max M₁ (1 / δ), fun M hM a b x N hdet hMx hD hN hne => ?_⟩
  have hM1 : 1 ≤ M := hM₁.trans ((le_max_left _ _).trans hM)
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hMδ : 1 / M ≤ δ := (one_div_le hM0 hδ).2 ((le_max_right _ _).trans hM)
  -- the summand at an inner point close to the right end of a block
  have hr0 : ∀ L r : ℕ, r < N → L < x.den → (r : ℝ) / M - L ≤ 1 - δ → 1 - 2 * δ ≤ (r : ℝ) / M - L →
      summand a c M r ≤ A * (M * Real.exp (M / c * (rate - κ / 144))) := by
    intro L r hrN hLq h1 h2
    rw [summand_eq hc hdet hMx hM1 hδ (by linarith) hne
      ((mem_blockRange hM0 (by linarith)).2 ⟨by linarith, h1⟩) hrN]
    have hw : ‖qPochhammer (movedRoot x) L‖ ^ 2 ≤ 4 ^ D := by
      have h := norm_qPochhammer_add_le (norm_movedRoot x) 0 L
      simp only [qPochhammer, range_zero, prod_empty, norm_one, one_pow, mul_one, zero_add] at h ⊢
      exact h.trans (pow_le_pow_right₀ (by norm_num) (hLq.le.trans hD))
    have hE := hexp M ((le_max_left _ _).trans hM) (r - e * L) _ (by linarith) h1
    simp only [zero_add, sum_range_one, pow_zero, one_mul, pow_one] at hE
    have hC : C₁ / M ≤ |C₁| :=
      (div_le_div_of_nonneg_right (le_abs_self _) hM0.le).trans (div_le_self (abs_nonneg _) hM1)
    have hp : phase ((r : ℝ) / M - L) ≤ rate - κ / 144 := by
      refine (hph _ (by linarith) (by linarith)).trans ?_
      have : (1 / 12 : ℝ) ^ 2 ≤ ((r : ℝ) / M - L - 5 / 6) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this hκ.le]
    calc _ ≤ 4 ^ D * Real.exp (|C₁| + B + Real.log M + M / c * (rate - κ / 144)) := by
          refine mul_le_mul hw (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          have h3 := (abs_le.1 (hB (r - e * L) _ (by linarith : δ ≤ (r : ℝ) / M - L) h1)).2
          linarith [(abs_le.1 hE).2,
            mul_le_mul_of_nonneg_left hp (div_nonneg hM0.le hcR.le)]
      _ ≤ _ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hM0, hA, add_mul, ← mul_assoc, ← mul_assoc,
            mul_assoc _ M]
          exact le_add_of_nonneg_right (by positivity)
  -- the step from such a point
  have hstep : ∀ L r : ℕ, L < x.den → r < N → (L : ℝ) + 1 - δ < (r : ℝ) / M →
      (r : ℝ) / M < L + 1 + δ →
      summand a c M r ≤ 4 * A * (M * Real.exp (M / c * (rate - ε / 2))) := by
    intro L r hLq hrN h1 h2
    set r₀ := ⌊((L : ℝ) + 1 - δ) * M⌋₊ with hr₀
    have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
    have hle : (r₀ : ℝ) ≤ ((L : ℝ) + 1 - δ) * M :=
      Nat.floor_le (mul_nonneg (by linarith) hM0.le)
    have hlt : ((L : ℝ) + 1 - δ) * M < r₀ + 1 := Nat.lt_floor_add_one _
    rw [lt_div_iff₀ hM0] at h1
    rw [div_lt_iff₀ hM0] at h2
    obtain ⟨n, rfl⟩ := Nat.le.dest (show r₀ ≤ r from Nat.cast_le.1 (hle.trans h1.le))
    push_cast at h1 h2
    have hb : summand a c M r₀ ≤ A * (M * Real.exp (M / c * (rate - κ / 144))) := by
      refine hr0 L r₀ (by omega) hLq (by rw [sub_le_iff_le_add, div_le_iff₀ hM0]; linarith) ?_
      rw [le_sub_iff_add_le, le_div_iff₀ hM0]
      have : 1 ≤ δ * M := by rwa [one_div_le hM0 hδ, div_le_iff₀' hδ] at hMδ
      linarith
    have hn : (n : ℝ) ≤ 2 * δ * M + 1 := by linarith
    calc summand a c M (r₀ + n) ≤ 4 ^ n * summand a c M r₀ :=
          norm_qPochhammer_add_le (norm_cuspRoot a c M) r₀ n
      _ ≤ (4 * Real.exp (2 * δ * M * Real.log 4)) *
            (A * (M * Real.exp (M / c * (rate - κ / 144)))) := by
          refine mul_le_mul ?_ hb (sq_nonneg _) (by positivity)
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
          nth_rw 2 [← Real.exp_log (show (0 : ℝ) < 4 by norm_num)]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hn hl4.le])
      _ = 4 * A * (M * Real.exp (2 * δ * M * Real.log 4 + M / c * (rate - κ / 144))) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          have h3 : 2 * δ * M * Real.log 4 ≤ M / c * (ε / 2) := by
            have := mul_le_mul_of_nonneg_left hδl hM0.le
            rw [mul_comm M (ε / c), div_mul_eq_mul_div] at this
            rw [div_mul_div_comm, mul_comm (c : ℝ), ← div_div]
            rw [mul_comm M ε]
            linarith [show ε * M / 2 / c = (ε * M / c) / 2 by ring]
          have h4 : ε ≤ κ / 288 := min_le_left _ _
          have h5 : M / c * ε ≤ M / c * (κ / 144) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  -- every summand off the middles
  have hall : ∀ r ∈ (range N).filter (fun r => ¬InMiddle M δ r),
      summand a c M r ≤ 4 * A * (M * Real.exp (M / c * (rate - ε / 2))) := by
    intro r hr
    obtain ⟨hrN, hmid⟩ := mem_filter.1 hr
    rw [mem_range] at hrN
    have hr0M : 0 ≤ (r : ℝ) / M := by positivity
    set L := ⌊(r : ℝ) / M⌋₊ with hL
    have hl := Nat.floor_le hr0M
    have hu := Nat.lt_floor_add_one ((r : ℝ) / M)
    rw [← hL] at hl hu
    have hLq : L < x.den := by
      rw [hL, Nat.floor_lt hr0M, div_lt_iff₀ hM0, mul_comm, ← hN]
      exact_mod_cast hrN
    rcases lt_or_ge ((r : ℝ) / M - L) δ with h | h
    · rcases Nat.eq_zero_or_eq_succ_pred L with h0 | h0
      · rw [h0, Nat.cast_zero, sub_zero, div_lt_iff₀ hM0] at h
        calc summand a c M r ≤ 4 ^ r * summand a c M 0 := by
              have := norm_qPochhammer_add_le (norm_cuspRoot a c M) 0 r
              rwa [zero_add] at this
          _ = Real.exp (r * Real.log 4) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; simp [summand, qPochhammer]
          _ ≤ 1 * (1 * Real.exp (M / c * (rate - ε / 2))) := by
              rw [one_mul, one_mul]
              refine Real.exp_le_exp.2 ?_
              have h4 : ε ≤ rate / 2 := min_le_right _ _
              have h5 : M / c * ε ≤ M / c * (rate - ε / 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              have h6 : δ * Real.log 4 * M ≤ ε / c * M :=
                mul_le_mul_of_nonneg_right (by nlinarith) hM0.le
              have h7 : M / c * ε = ε / c * M := by ring
              nlinarith [mul_le_mul_of_nonneg_right h.le hl4.le]
          _ ≤ _ := mul_le_mul (by
              rw [hA]; linarith [show (0 : ℝ) ≤ 4 ^ D * Real.exp (|C₁| + B) by positivity])
              (mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le) (by positivity) (by positivity)
      · have hc' : ((L.pred : ℕ) : ℝ) + 1 = L := by exact_mod_cast h0.symm
        exact hstep L.pred r (by omega) hrN (by linarith) (by linarith)
    · exact hstep L r hLq hrN (by
        by_contra! h'
        exact hmid ⟨h, by rw [← hL]; linarith⟩) (by linarith)
  have hcard : (((range N).filter fun r => ¬InMiddle M δ r).card : ℝ) ≤ M * D := by
    refine le_trans (Nat.cast_le.2 ((card_filter_le _ _).trans (card_range N).le)) ?_
    rw [hN]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hM0.le
  refine (sum_le_card_nsmul _ _ _ hall).trans ?_
  rw [nsmul_eq_mul]
  have hA0 : 0 ≤ A := by positivity
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  have hfast := mul_exp_neg_le (u := ε / (2 * c)) (by positivity) hM1 m
  have e1 : M * Real.exp (M / c * (rate - ε / 2)) * M =
      growth c M * (√M * Real.exp (-(ε / (2 * c) * M))) := by
    rw [growth, mul_sub, sub_eq_add_neg, Real.exp_add,
      show -(ε / (2 * c) * M) = -(M / c * (ε / 2)) by ring]
    linear_combination (-(Real.exp (M / c * rate) * Real.exp (-(M / c * (ε / 2))) * M)) *
      Real.mul_self_sqrt hM0.le
  calc M * D * (4 * A * (M * Real.exp (M / c * (rate - ε / 2))))
      = D * (4 * A) * (growth c M * (√M * Real.exp (-(ε / (2 * c) * M)))) := by rw [← e1]; ring
    _ ≤ D * (4 * A) * (growth c M * ((m + 1).factorial / (ε / (2 * c)) ^ (m + 1) * M⁻¹ ^ m)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfast ?_) (by positivity)
        rw [growth]; positivity
    _ = _ := by ring

/-- **The expansion at a cusp.** The coefficients serve all `e` inverse to `a` modulo `c`, all
denominators and all orders. -/
theorem exists_value_cusp_expansion (hc : 0 < c) (e₀ : ℤ) :
    ∃ φ : ℕ → ℝ, 0 < φ 0 ∧ ∀ e : ℤ, e ≡ e₀ [ZMOD c] → ∀ D m : ℕ, ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ (a b : ℤ) (x : ℚ) (N : ℕ), a * e - b * c = 1 → M = c * x + e → x.den ≤ D →
        (N : ℝ) = M * x.den → (∀ j, 1 ≤ j → j < N → cuspRoot a c M ^ j ≠ 1) →
        |value N (cuspRoot a c M) / (value x.den (movedRoot x) * growth c M) -
          ∑ i ∈ range m, φ i * M⁻¹ ^ i| ≤ C * M⁻¹ ^ m := by
  obtain ⟨δ, hδ, hδ', hrest⟩ := exists_rest_le hc e₀
  obtain ⟨φ, hφ0, hφ⟩ := exists_blockSum_expansion hc e₀ hδ (hδ'.trans (by norm_num))
  refine ⟨φ, hφ0, fun e he D m => ?_⟩
  obtain ⟨C₁, M₁, h₁⟩ := hrest D m
  obtain ⟨C₂, M₂, h₂⟩ := hφ m
  refine ⟨C₂ + |C₁|, max 1 (max M₁ M₂), fun M hM a b x N hdet hMx hD hN hne => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hg : 0 < growth c M := by
    rw [growth]
    have := one_pos.trans_le hM1
    positivity
  -- move from `e` to `e₀`: shift `x` by an integer
  obtain ⟨t, ht⟩ : (c : ℤ) ∣ e - e₀ := (Int.ModEq.dvd he.symm)
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = x + t := ⟨_, rfl⟩
  have hden : y.den = x.den := by rw [hy, Rat.add_intCast_den]
  have hroot : movedRoot y = movedRoot x := by
    rw [movedRoot, movedRoot, hy, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-t, by push_cast; ring⟩
  have hdet' : a * e₀ - (b - a * t) * c = 1 := by
    linear_combination hdet - a * ht
  have hMy : M = c * (y : ℝ) + e₀ := by
    have h : (e : ℝ) - e₀ = c * t := by exact_mod_cast ht
    rw [hy, hMx]
    push_cast
    linear_combination h
  rw [← hden] at hN hD ⊢
  rw [← hroot]
  have hr := h₁ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) a _ y N hdet' hMy hD hN hne
  have hb := fun L => h₂ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) L
  classical
  rw [value_cusp_eq hc hdet' hMy hM1 hδ (hδ'.trans (by norm_num)) hN hne]
  set w := fun L => ‖qPochhammer (movedRoot y) L‖ ^ 2 with hw
  set R := ∑ r ∈ (range N).filter (fun r => ¬InMiddle M δ r), summand a c M r
  set P := ∑ i ∈ range m, φ i * M⁻¹ ^ i
  have hV : 1 ≤ value y.den (movedRoot y) := one_le_value y.pos _
  have hV0 : 0 < value y.den (movedRoot y) := one_pos.trans_le hV
  have hR0 : 0 ≤ R := sum_nonneg fun r _ => sq_nonneg _
  have hmid : |(∑ L ∈ range y.den, w L * blockSum c e₀ M δ L) -
      value y.den (movedRoot y) * growth c M * P| ≤
      C₂ * M⁻¹ ^ m * (value y.den (movedRoot y) * growth c M) := by
    rw [show value y.den (movedRoot y) = ∑ L ∈ range y.den, w L from rfl, mul_assoc, sum_mul,
      ← sum_sub_distrib, sum_mul, mul_sum (range y.den)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun L _ => ?_)
    have hw0 : 0 ≤ w L := sq_nonneg _
    have e1 : w L * blockSum c e₀ M δ L - w L * (growth c M * P) =
        w L * growth c M * (blockSum c e₀ M δ L / growth c M - P) := by field_simp
    rw [e1, abs_mul, abs_of_nonneg (mul_nonneg hw0 hg.le), mul_comm (C₂ * M⁻¹ ^ m)]
    exact mul_le_mul_of_nonneg_left (hb L) (mul_nonneg hw0 hg.le)
  have hR1 : R ≤ |C₁| * M⁻¹ ^ m * (value y.den (movedRoot y) * growth c M) := by
    calc R ≤ C₁ * growth c M * M⁻¹ ^ m := hr
      _ ≤ |C₁| * M⁻¹ ^ m * (1 * growth c M) := by
          rw [one_mul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hg.le
      _ ≤ _ := by gcongr
  have hden0 : 0 < value y.den (movedRoot y) * growth c M := mul_pos hV0 hg
  rw [div_sub' hden0.ne', abs_div, abs_of_pos hden0, div_le_iff₀ hden0, add_mul, add_mul]
  rw [abs_le] at hmid ⊢
  constructor <;> linarith [hmid.1, hmid.2]

end VolumeConjecture.ModularityAux.FigureEight

end
