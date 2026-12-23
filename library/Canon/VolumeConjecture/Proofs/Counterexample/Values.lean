import Canon.VolumeConjecture.Proofs.Counterexample.Dual

/-!
# The values of the cable

Both sides of the cabling identity, times `v - v⁻¹`, vanish at `T = exp (2πi/(4N))`, so the value
of the cable is read off from the first order terms.  The colour `N` gives the square of the
figure-eight value, and it occurs for odd `N` only; all other colours give exponentially less.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.exists_eval_cable_bounds`: for odd `N` the value is
  the square of the figure-eight value, for even `N` zero, up to exponentially less.
-/

open Finset Filter Topology LaurentPolynomial ColoredJones

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The value of the cable at `T = exp (2πi/(4N))`. -/
def cableValue (N : ℕ) : ℂ :=
  eval₂ (Int.castRingHom ℂ) (rootPoint N) (normalized N (5 * 2) (cableWord 5 sumWord))

/-- The quantum integers times `v - v⁻¹` are the brackets. -/
theorem sub_inv_mul_qInt_eq_brace (m : ℤ) :
    ((v : LaurentPolynomial ℤ) - ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) *
      QuantumGroup.qInt v m = T (2 * m) - T (-(2 * m)) := by
  have hpow : ∀ k : ℤ, ((v ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (2 * k) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, val_v, ← T_add, mul_add, mul_one]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih, val_v_inv, ← T_add, mul_sub, mul_one, sub_eq_add_neg]
  rw [QuantumGroup.sub_inv_mul_qInt, hpow, hpow, mul_neg]

/-- One term of the right side of the cabling identity times `v - v⁻¹`. -/
def cableTerm (n k : ℕ) : LaurentPolynomial ℤ :=
  (-1) ^ (n - k) * T (2 * ((n : ℤ) ^ 2 + 2 * n) - 2 * (k : ℤ) ^ 2 - 2 * k) *
    ((T (2 * (2 * (k : ℤ) + 1)) - T (-(2 * (2 * (k : ℤ) + 1)))) * figureEightPoly (2 * k + 1) ^ 2)

/-- The cabling identity times `v - v⁻¹`. -/
theorem brace_mul_normalized_cable (n : ℕ) :
    (T (2 * ((n : ℤ) + 1)) - T (-(2 * ((n : ℤ) + 1)))) *
        normalized (n + 1) (5 * 2) (cableWord 5 sumWord) =
      ∑ k ∈ range (n + 1), cableTerm n k := by
  rw [← sub_inv_mul_qInt_eq_brace, mul_assoc, qInt_mul_normalized_cable, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [cableTerm, ← sub_inv_mul_qInt_eq_brace]
  ring

variable {N : ℕ}

/-- `ζ ^ (2 N) = -1`. -/
theorem rootPoint_zpow_two_mul (hN : 0 < N) :
    ((rootPoint N ^ (2 * (N : ℤ)) : ℂˣ) : ℂ) = -1 := by
  rw [Units.val_zpow_eq_zpow_val, rootPoint, Units.val_mk0, ← Complex.exp_int_mul,
    ← Complex.exp_pi_mul_I]
  congr 1
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp
  ring

/-- The bracket of `N` at the root of unity. -/
theorem dualEval_brace_self (hN : 0 < N) :
    TrivSqZeroExt.fst (dualEval N (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ))))) = 0 ∧
      TrivSqZeroExt.snd (dualEval N (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ))))) = -(4 * N) := by
  have h2 := rootPoint_zpow_two_mul hN
  have h3 : ((rootPoint N ^ (-(2 * (N : ℤ))) : ℂˣ) : ℂ) = -1 := by
    rw [zpow_neg, Units.val_inv_eq_inv_val, h2, inv_neg, inv_one]
  rw [map_sub, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, (dualEval_T N _).1, (dualEval_T N _).1,
    (dualEval_T N _).2, (dualEval_T N _).2, h2, h3]
  constructor
  · ring
  · push_cast
    ring

/-- The parts of the sign times the power of `T` of a term. -/
theorem dualEval_sign_mul_T (N j : ℕ) (e : ℤ) :
    ‖TrivSqZeroExt.fst (dualEval N ((-1) ^ j * T e))‖ = 1 ∧
      ‖TrivSqZeroExt.snd (dualEval N ((-1) ^ j * T e))‖ = |(e : ℝ)| := by
  rcases neg_one_pow_eq_or (LaurentPolynomial ℤ) j with h | h
  · rw [h, one_mul, (dualEval_T N e).1, (dualEval_T N e).2, norm_mul, norm_rootPoint_zpow,
      Complex.norm_intCast, mul_one]
    exact ⟨rfl, rfl⟩
  · rw [h, neg_one_mul, map_neg, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg, norm_neg, norm_neg,
      (dualEval_T N e).1, (dualEval_T N e).2, norm_mul, norm_rootPoint_zpow, Complex.norm_intCast,
      mul_one]
    exact ⟨rfl, rfl⟩

/-- The parts of a bracket. -/
theorem norm_dualEval_brace_le (N : ℕ) (m : ℤ) :
    ‖TrivSqZeroExt.fst (dualEval N (T (2 * m) - T (-(2 * m))))‖ ≤ 2 ∧
      ‖TrivSqZeroExt.snd (dualEval N (T (2 * m) - T (-(2 * m))))‖ ≤ 4 * |(m : ℝ)| := by
  rw [map_sub, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, (dualEval_T N _).1, (dualEval_T N _).1,
    (dualEval_T N _).2, (dualEval_T N _).2]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_rootPoint_zpow, norm_rootPoint_zpow]
    norm_num
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_rootPoint_zpow, norm_rootPoint_zpow, mul_one, mul_one,
      Complex.norm_intCast, Complex.norm_intCast]
    push_cast
    rw [abs_neg, abs_mul, abs_two]
    linarith [abs_nonneg (m : ℝ)]

/-- The first order term of a product with a square. -/
theorem snd_mul_mul_sq (x y z : DualNumber ℂ) :
    TrivSqZeroExt.snd (x * (y * z ^ 2)) =
      TrivSqZeroExt.fst x * (TrivSqZeroExt.fst y * (2 * TrivSqZeroExt.fst z * TrivSqZeroExt.snd z) +
          TrivSqZeroExt.snd y * TrivSqZeroExt.fst z ^ 2) +
        TrivSqZeroExt.snd x * (TrivSqZeroExt.fst y * TrivSqZeroExt.fst z ^ 2) := by
  simp only [sq, DualNumber.snd_mul, TrivSqZeroExt.fst_mul]
  ring

/-- The exponents of the terms are at most `4 N²`. -/
theorem abs_exponent_le {n k : ℕ} (hk : k ≤ n) :
    |((2 * ((n : ℤ) ^ 2 + 2 * n) - 2 * (k : ℤ) ^ 2 - 2 * k : ℤ) : ℝ)| ≤
      4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul hk' hk' h0 (Nat.cast_nonneg n)]

/-- The term of a colour other than `N` is exponentially smaller than the square of the value for
the colour `N`. -/
theorem norm_snd_cableTerm_le {n k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hfar : ∀ x, 2 * x ≤ n + 1 →
      |shortSum (n + 1) x| ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (δ * diagSum (n + 1)))
    (hk : k ≤ n) (hne : 2 * k + 1 ≠ n + 1) :
    ‖TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k))‖ ≤
      528 * ((n + 1 : ℕ) : ℝ) ^ 8 * (δ * diagSum (n + 1) ^ 2) := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  set N := n + 1 with hNdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (2 * k + 1) % N ≠ 0 := by
    intro h
    have h1 := Nat.mod_add_div (2 * k + 1) N
    rw [h, zero_add] at h1
    have h2 : (2 * k + 1) / N < 2 := Nat.div_lt_of_lt_mul (by omega)
    interval_cases hq : (2 * k + 1) / N <;> omega
  have hM : 1 ≤ diagSum N := one_le_diagSum hN
  obtain ⟨-, hxN, -⟩ := colourDist_spec hN ha
  have he' := norm_snd_figureEightPoly_le hN ha (show 2 * k + 1 < 2 * N by omega)
  have he : ‖TrivSqZeroExt.fst (dualEval N (figureEightPoly (2 * k + 1)))‖ ≤
      (N : ℝ) ^ 3 * (δ * diagSum N) := by
    rw [fst_figureEightPoly_eq_shortSum hN ha, Complex.norm_real, Real.norm_eq_abs]
    exact hfar _ hxN
  obtain ⟨hx1, hx2⟩ := dualEval_sign_mul_T N (n - k)
    (2 * ((n : ℤ) ^ 2 + 2 * n) - 2 * (k : ℤ) ^ 2 - 2 * k)
  obtain ⟨hy1, hy2⟩ := norm_dualEval_brace_le N (2 * (k : ℤ) + 1)
  have hx2' := hx2.trans_le (abs_exponent_le hk)
  rw [← hNdef] at hx2'
  have hy2' : ‖TrivSqZeroExt.snd (dualEval N
      (T (2 * (2 * (k : ℤ) + 1)) - T (-(2 * (2 * (k : ℤ) + 1)))))‖ ≤ 8 * (N : ℝ) := by
    refine hy2.trans ?_
    have hk2 : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (show 2 * k + 1 ≤ 2 * N by omega)
    push_cast at hk2 ⊢
    rw [abs_of_nonneg (by positivity)]
    linarith
  rw [cableTerm, map_mul, map_mul (dualEval N) (_ - _), map_pow _ (figureEightPoly _),
    snd_mul_mul_sq]
  set X₀ := TrivSqZeroExt.fst (dualEval N ((-1) ^ (n - k) *
    T (2 * ((n : ℤ) ^ 2 + 2 * n) - 2 * (k : ℤ) ^ 2 - 2 * k)))
  set X₁ := TrivSqZeroExt.snd (dualEval N ((-1) ^ (n - k) *
    T (2 * ((n : ℤ) ^ 2 + 2 * n) - 2 * (k : ℤ) ^ 2 - 2 * k)))
  set Y₀ := TrivSqZeroExt.fst (dualEval N
    (T (2 * (2 * (k : ℤ) + 1)) - T (-(2 * (2 * (k : ℤ) + 1)))))
  set Y₁ := TrivSqZeroExt.snd (dualEval N
    (T (2 * (2 * (k : ℤ) + 1)) - T (-(2 * (2 * (k : ℤ) + 1)))))
  set Z₀ := TrivSqZeroExt.fst (dualEval N (figureEightPoly (2 * k + 1)))
  set Z₁ := TrivSqZeroExt.snd (dualEval N (figureEightPoly (2 * k + 1)))
  have hp : 0 ≤ δ * diagSum N ^ 2 := by positivity
  have hZ0 : ‖Z₀‖ ^ 2 ≤ (N : ℝ) ^ 6 * (δ * diagSum N ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
    rw [show ((N : ℝ) ^ 3 * (δ * diagSum N)) ^ 2 = (N : ℝ) ^ 6 * (δ * (δ * diagSum N ^ 2)) by
      ring]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp hδ) (by positivity)
  have hZ01 : ‖Z₀‖ * ‖Z₁‖ ≤ 128 * (N : ℝ) ^ 8 * (δ * diagSum N ^ 2) := by
    refine (mul_le_mul he he' (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  calc ‖X₀ * (Y₀ * (2 * Z₀ * Z₁) + Y₁ * Z₀ ^ 2) + X₁ * (Y₀ * Z₀ ^ 2)‖
      ≤ ‖X₀‖ * (‖Y₀‖ * (2 * (‖Z₀‖ * ‖Z₁‖)) + ‖Y₁‖ * ‖Z₀‖ ^ 2) +
          ‖X₁‖ * (‖Y₀‖ * ‖Z₀‖ ^ 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
        · rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _)
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_assoc]
        · simp only [norm_mul, norm_pow]
    _ ≤ 1 * (2 * (2 * (128 * (N : ℝ) ^ 8 * (δ * diagSum N ^ 2))) +
          8 * N * ((N : ℝ) ^ 6 * (δ * diagSum N ^ 2))) +
          4 * (N : ℝ) ^ 2 * (2 * ((N : ℝ) ^ 6 * (δ * diagSum N ^ 2))) := by
        rw [hx1]
        gcongr
    _ = (520 * (N : ℝ) ^ 8 + 8 * (N : ℝ) ^ 7) * (δ * diagSum N ^ 2) := by ring
    _ ≤ 528 * (N : ℝ) ^ 8 * (δ * diagSum N ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hp
        have := pow_le_pow_right₀ hN1 (show 7 ≤ 8 by norm_num)
        linarith

/-- The term of the colour `N`. -/
theorem norm_snd_cableTerm_self {n k : ℕ} (h : 2 * k + 1 = n + 1) :
    ‖TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k))‖ =
      4 * ((n + 1 : ℕ) : ℝ) * diagSum (n + 1) ^ 2 := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  have hk : (2 * (k : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by exact_mod_cast h
  obtain ⟨hy1, hy2⟩ := dualEval_brace_self hN
  rw [cableTerm, map_mul, map_mul (dualEval _) (_ - _), map_pow _ (figureEightPoly _),
    snd_mul_mul_sq, hk, hy1, hy2, h, fst_figureEightPoly_self hN, zero_mul, zero_mul, zero_add,
    mul_zero, add_zero, norm_mul, (dualEval_sign_mul_T _ _ _).1, one_mul, norm_mul, norm_neg,
    norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The first order term of the left side is the value of the cable times `-4 N`. -/
theorem snd_brace_mul (n : ℕ) :
    ‖TrivSqZeroExt.snd (∑ k ∈ range (n + 1), dualEval (n + 1) (cableTerm n k))‖ =
      4 * ((n + 1 : ℕ) : ℝ) * ‖cableValue (n + 1)‖ := by
  obtain ⟨hy1, hy2⟩ := dualEval_brace_self (Nat.succ_pos n)
  rw [Nat.cast_succ] at hy1 hy2
  rw [← map_sum, ← brace_mul_normalized_cable, map_mul, DualNumber.snd_mul, hy1, zero_mul,
    zero_add, hy2, fst_dualEval, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat]
  push_cast
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  push_cast
  rfl

/-- **The values of the cable.** For odd `N` the value is the square of the figure-eight value,
for even `N` it is zero, up to exponentially less than that square. -/
theorem exists_eval_cable_bounds :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop,
      (Even N → ‖cableValue N‖ ≤ 132 * (N : ℝ) ^ 8 * (Real.exp (-(ε * N)) * diagSum N ^ 2)) ∧
        (Odd N →
          (1 - 132 * (N : ℝ) ^ 8 * Real.exp (-(ε * N))) * diagSum N ^ 2 ≤ ‖cableValue N‖) := by
  obtain ⟨ε, hε, hev⟩ := exists_abs_shortSum_le_all
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with N hfar hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set δ := Real.exp (-(ε * ((n + 1 : ℕ) : ℝ)))
  have hδ : δ ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ ε * ((n + 1 : ℕ) : ℝ) := by positivity
    linarith)
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  have hsnd := snd_brace_mul n
  rw [TrivSqZeroExt.snd_sum] at hsnd
  set B := 528 * ((n + 1 : ℕ) : ℝ) ^ 8 * (δ * diagSum (n + 1) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ k ∈ range (n + 1), 2 * k + 1 ≠ n + 1 →
      ‖TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k))‖ ≤ B := fun k hk hne =>
    norm_snd_cableTerm_le hδ0 hδ hfar (Nat.lt_succ_iff.1 (mem_range.1 hk)) hne
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  constructor
  · intro he
    have hle := (norm_sum_le (range (n + 1)) fun k =>
      TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k))).trans (sum_le_sum fun k hk =>
        hterm k hk fun hh => by obtain ⟨j, hj⟩ := he; omega)
    rw [hsnd, sum_const, card_range, nsmul_eq_mul, hB] at hle
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) by positivity)
    linarith
  · intro ho
    obtain ⟨k₀, hk₀⟩ := ho
    have hmem : k₀ ∈ range (n + 1) := mem_range.2 (by omega)
    rw [← add_sum_erase _ _ hmem] at hsnd
    have hrest : ‖∑ k ∈ (range (n + 1)).erase k₀,
        TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k))‖ ≤ ((n + 1 : ℕ) : ℝ) * B := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => hterm k (mem_of_mem_erase hk)
        fun hh => ne_of_mem_erase hk (by omega)).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hB0
      exact_mod_cast (card_le_card (erase_subset _ _)).trans (card_range (n + 1)).le
    have htri := norm_sub_le
      (TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k₀)) + ∑ k ∈ (range (n + 1)).erase k₀,
        TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k)))
      (∑ k ∈ (range (n + 1)).erase k₀, TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k)))
    rw [add_sub_cancel_right, norm_snd_cableTerm_self (by omega), hsnd] at htri
    rw [hB] at hrest
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) by positivity)
    linarith

end ConjectureProofs.VolumeConjecture.Cable
