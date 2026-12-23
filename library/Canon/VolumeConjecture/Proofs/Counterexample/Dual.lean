import Canon.VolumeConjecture.Proofs.Counterexample.Instance
import Canon.VolumeConjecture.Proofs.Counterexample.Middle
import Mathlib.Algebra.DualNumber

/-!
# The figure-eight polynomials to first order at the root of unity

The figure-eight polynomials are evaluated at `T = ζ (1 + ε)` in the dual numbers, `ζ` being
`exp (2πi/(4N))`: for a colour that is no multiple of `N` both the value and the first order term
are controlled by the value for the colour `N`.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.dualEval`: the evaluation.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.fst_figureEightPoly_eq_shortSum`: the value.
* `ConjectureProofs.VolumeConjecture.Cable.norm_snd_figureEightPoly_le`: the first order term.
-/

open Finset Filter Topology LaurentPolynomial

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The point `T = exp (2πi/(4N))`. -/
def rootPoint (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _)

/-- The point `T = ζ (1 + ε)` of the dual numbers over `ζ = exp (2πi/(4N))`. -/
def dualPoint (N : ℕ) : (DualNumber ℂ)ˣ where
  val := TrivSqZeroExt.inl (rootPoint N : ℂ) + TrivSqZeroExt.inr (rootPoint N : ℂ)
  inv := TrivSqZeroExt.inl (((rootPoint N)⁻¹ : ℂˣ) : ℂ) +
    TrivSqZeroExt.inr (-(((rootPoint N)⁻¹ : ℂˣ) : ℂ))
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The evaluation in the dual numbers. -/
def dualEval (N : ℕ) : LaurentPolynomial ℤ →+* DualNumber ℂ :=
  eval₂ (Int.castRingHom _) (dualPoint N)

/-- The powers of `T` in the dual numbers. -/
theorem dualEval_T (N : ℕ) (m : ℤ) :
    TrivSqZeroExt.fst (dualEval N (T m)) = ((rootPoint N ^ m : ℂˣ) : ℂ) ∧
      TrivSqZeroExt.snd (dualEval N (T m)) = m * ((rootPoint N ^ m : ℂˣ) : ℂ) := by
  rw [dualEval, eval₂_T]
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul]
    constructor
    · rw [TrivSqZeroExt.fst_mul, ih.1]
      simp [dualPoint]
    · rw [DualNumber.snd_mul, ih.1, ih.2]
      simp only [dualPoint, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]
      push_cast
      ring
  | pred i ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul]
    constructor
    · rw [TrivSqZeroExt.fst_mul, ih.1]
      simp [dualPoint]
    · rw [DualNumber.snd_mul, ih.1, ih.2]
      simp only [dualPoint, Units.inv_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        add_zero, zero_add]
      push_cast
      ring

/-- The value part of the dual evaluation is the evaluation at `ζ`. -/
theorem fst_dualEval (N : ℕ) (P : LaurentPolynomial ℤ) :
    TrivSqZeroExt.fst (dualEval N P) = eval₂ (Int.castRingHom ℂ) (rootPoint N) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.fst_add, hp, hq]
  | C_mul_T m c =>
    rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, (dualEval_T N m).1]
    simp [dualEval]

/-- The first order part of a product. -/
theorem snd_prod {ι : Type*} [DecidableEq ι] (f : ι → DualNumber ℂ) (s : Finset ι) :
    TrivSqZeroExt.snd (∏ i ∈ s, f i) =
      ∑ i ∈ s, TrivSqZeroExt.snd (f i) * ∏ j ∈ s.erase i, TrivSqZeroExt.fst (f j) := by
  have hfst : ∀ t : Finset ι, TrivSqZeroExt.fst (∏ i ∈ t, f i) =
      ∏ i ∈ t, TrivSqZeroExt.fst (f i) := fun t =>
    map_prod (TrivSqZeroExt.fstHom ℂ ℂ ℂ) f t
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, DualNumber.snd_mul, hfst, ih, sum_insert ha, erase_insert ha, mul_sum,
      add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [erase_insert_of_ne (fun h : a = i => ha (h ▸ hi)), prod_insert (by simp [ha])]
    ring

/-- `ζ ^ (4 m)` is `exp (2πi m/N)`. -/
theorem rootPoint_zpow_four (N : ℕ) (m : ℤ) :
    ((rootPoint N ^ (4 * m) : ℂˣ) : ℂ) =
      Complex.exp (((2 * Real.pi * m / N : ℝ) : ℂ) * Complex.I) := by
  rw [Units.val_zpow_eq_zpow_val, rootPoint, Units.val_mk0, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The powers of `ζ` have norm `1`. -/
theorem norm_rootPoint_zpow (N : ℕ) (m : ℤ) : ‖((rootPoint N ^ m : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, rootPoint, Units.val_mk0, Complex.norm_exp]
  simp

/-- One factor of Habiro's formula for the colour `a`. -/
def habiroFactor (a i : ℕ) : LaurentPolynomial ℤ :=
  T (4 * (a : ℤ)) + T (-(4 * (a : ℤ))) - T (4 * ((i : ℤ) + 1)) - T (-(4 * ((i : ℤ) + 1)))

/-- The value of a factor. -/
theorem fst_habiroFactor (N a i : ℕ) :
    TrivSqZeroExt.fst (dualEval N (habiroFactor a i)) = (cosDiff N a (i + 1) : ℂ) := by
  rw [habiroFactor, map_sub, map_sub, map_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_add, (dualEval_T N _).1, (dualEval_T N _).1, (dualEval_T N _).1,
    (dualEval_T N _).1, ← mul_neg, ← mul_neg, rootPoint_zpow_four, rootPoint_zpow_four,
    rootPoint_zpow_four, rootPoint_zpow_four, cosDiff]
  push_cast
  rw [Complex.cos, Complex.cos]
  ring_nf

/-- The first order term of a factor. -/
theorem snd_habiroFactor (N a i : ℕ) :
    TrivSqZeroExt.snd (dualEval N (habiroFactor a i)) =
      ((8 * (a * Real.sin (2 * Real.pi * a / N) -
        ((i + 1 : ℕ) : ℝ) * Real.sin (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / N)) : ℝ) : ℂ) *
          Complex.I := by
  rw [habiroFactor, map_sub, map_sub, map_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_add, (dualEval_T N _).2, (dualEval_T N _).2, (dualEval_T N _).2,
    (dualEval_T N _).2, ← mul_neg, ← mul_neg, rootPoint_zpow_four, rootPoint_zpow_four,
    rootPoint_zpow_four, rootPoint_zpow_four]
  push_cast
  rw [Complex.sin, Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The polynomial of the colour `a` in the factors. -/
theorem figureEightPoly_eq (a : ℕ) :
    figureEightPoly a = ∑ n ∈ range a, ∏ i ∈ range n, habiroFactor a i :=
  ColoredJones.normalized_figureEight_eq_sum a

/-- The value of a product of factors. -/
theorem fst_prod_habiroFactor (N a : ℕ) (s : Finset ℕ) :
    ∏ i ∈ s, TrivSqZeroExt.fst (dualEval N (habiroFactor a i)) =
      ((∏ i ∈ s, cosDiff N a (i + 1) : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => fst_habiroFactor N a i

/-- The value of the polynomial of the colour `a`. -/
theorem fst_figureEightPoly (N a : ℕ) :
    TrivSqZeroExt.fst (dualEval N (figureEightPoly a)) =
      ((∑ n ∈ range a, ∏ i ∈ range n, cosDiff N a (i + 1) : ℝ) : ℂ) := by
  rw [figureEightPoly_eq, map_sum, TrivSqZeroExt.fst_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_prod, ← fst_prod_habiroFactor]
  exact map_prod (TrivSqZeroExt.fstHom ℂ ℂ ℂ) _ _

variable {N a : ℕ}

/-- The distance of a colour to the multiples of `N`. -/
def colourDist (N a : ℕ) : ℕ :=
  min (a % N) (N - a % N)

/-- A colour enters the differences of cosines only through its distance. -/
theorem cosDiff_colourDist (hN : 0 < N) (j : ℕ) :
    cosDiff N a j = cosDiff N (colourDist N a) j := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : Real.cos (2 * Real.pi * a / N) =
      Real.cos (2 * Real.pi * ((a % N : ℕ) : ℝ) / N) := by
    conv_lhs => rw [← Nat.mod_add_div a N]
    push_cast
    rw [show 2 * Real.pi * (((a % N : ℕ) : ℝ) + N * ((a / N : ℕ) : ℝ)) / N =
      2 * Real.pi * ((a % N : ℕ) : ℝ) / N + ((a / N : ℕ) : ℝ) * (2 * Real.pi) by field_simp,
      Real.cos_add_nat_mul_two_pi]
  rw [cosDiff, cosDiff, h1, colourDist]
  rcases le_total (a % N) (N - a % N) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.cast_sub (Nat.mod_lt a hN).le,
      show 2 * Real.pi * ((N : ℝ) - ((a % N : ℕ) : ℝ)) / N =
        2 * Real.pi - 2 * Real.pi * ((a % N : ℕ) : ℝ) / N by field_simp, Real.cos_two_pi_sub]

/-- The facts on the distance of a colour that is no multiple of `N`. -/
theorem colourDist_spec (hN : 0 < N) (ha : a % N ≠ 0) :
    0 < colourDist N a ∧ 2 * colourDist N a ≤ N ∧ colourDist N a ≤ a := by
  have h1 := Nat.mod_lt a hN
  have h2 := Nat.mod_le a N
  rw [colourDist]
  omega

/-- The value of a colour that is no multiple of `N`. -/
theorem fst_figureEightPoly_eq_shortSum (hN : 0 < N) (ha : a % N ≠ 0) :
    TrivSqZeroExt.fst (dualEval N (figureEightPoly a)) =
      (shortSum N (colourDist N a) : ℂ) := by
  obtain ⟨hx0, -, hxa⟩ := colourDist_spec hN ha
  rw [fst_figureEightPoly, shortSum, ← sum_range_add_sum_Ico _ hxa,
    sum_eq_zero (s := Ico (colourDist N a) a) fun n hn => ?_, add_zero]
  · exact congrArg Complex.ofReal
      (sum_congr rfl fun n _ => prod_congr rfl fun i _ => cosDiff_colourDist hN _)
  · rw [prod_congr rfl fun i _ => cosDiff_colourDist hN (i + 1)]
    exact prod_cosDiff_eq_zero hx0 (Finset.mem_Ico.1 hn).1

/-- The value for the colour `N`. -/
theorem fst_figureEightPoly_self (hN : 0 < N) :
    TrivSqZeroExt.fst (dualEval N (figureEightPoly N)) = (diagSum N : ℂ) := by
  rw [fst_figureEightPoly, ← figureEightSum_one_eq_diagSum]
  congr 1
  refine sum_congr rfl fun n _ => prod_congr rfl fun i _ => ?_
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [cosDiff, _root_.VolumeConjecture.figureEightFactor, mul_one,
    mul_div_assoc (2 * Real.pi) (N : ℝ), div_self hNr, mul_one]

/-- The products of differences of cosines without one factor, times the first order term of
that factor, are at most a power of `N` times the value for the colour `N`. -/
theorem norm_snd_mul_prod_le (hN : 0 < N) (ha : a % N ≠ 0) (ha2 : a < 2 * N) {n i : ℕ}
    (hn : n < a) (hi : i < n) :
    ‖TrivSqZeroExt.snd (dualEval N (habiroFactor a i))‖ *
      |∏ j ∈ (range n).erase i, cosDiff N a (j + 1)| ≤ 32 * N * ((N : ℝ) ^ 2 * diagSum N) := by
  obtain ⟨hx0, hxN, -⟩ := colourDist_spec hN ha
  set x := colourDist N a with hx
  rw [prod_congr rfl fun j _ => cosDiff_colourDist (a := a) hN (j + 1), ← hx]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : 0 < diagSum N := zero_lt_one.trans_le (one_le_diagSum hN)
  have hs : ‖TrivSqZeroExt.snd (dualEval N (habiroFactor a i))‖ ≤ 32 * N := by
    rw [snd_habiroFactor, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul]
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (show i + 1 ≤ 2 * N by omega)
    have ha' : (a : ℝ) ≤ 2 * N := by exact_mod_cast ha2.le
    have h1 : ∀ b θ : ℝ, 0 ≤ b → |b * Real.sin θ| ≤ b := fun b θ hb => by
      rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_of_le_one_right hb (Real.abs_sin_le_one θ)
    have h2 := abs_sub (a * Real.sin (2 * Real.pi * a / N))
      (((i + 1 : ℕ) : ℝ) * Real.sin (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / N))
    have h3 := h1 a (2 * Real.pi * a / N) (Nat.cast_nonneg a)
    have h4 := h1 _ (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / N) (Nat.cast_nonneg (i + 1))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    linarith
  have hbound : 0 ≤ 32 * (N : ℝ) * ((N : ℝ) ^ 2 * diagSum N) := by positivity
  have hfinish : ∀ R : ℝ, |R| ≤ (N : ℝ) ^ 2 * diagSum N →
      ‖TrivSqZeroExt.snd (dualEval N (habiroFactor a i))‖ * |R| ≤
        32 * N * ((N : ℝ) ^ 2 * diagSum N) :=
    fun R hR => mul_le_mul hs hR (abs_nonneg _) (by positivity)
  have hsine : ∀ m, 0 < m → m < N → 4 / (N : ℝ) ≤ sine N m := fun m h0 h => four_div_le_sine h0 h
  have hN2 : (4 / (N : ℝ)) * (4 / N) * ((N : ℝ) ^ 2 * diagSum N) = 16 * diagSum N := by
    field_simp
    ring
  rcases lt_or_ge n x with hnx | hnx
  · -- no factor vanishes
    refine hfinish _ ?_
    have hmul := mul_prod_erase (range n) (fun j => |cosDiff N x (j + 1)|) (mem_range.2 hi)
    rw [abs_prod]
    set R := ∏ j ∈ (range n).erase i, |cosDiff N x (j + 1)|
    have h4 := four_mul_abs_prod_cosDiff_le hxN hnx
    rw [abs_prod, ← hmul] at h4
    have hfac : (4 / (N : ℝ)) * (4 / N) ≤ |cosDiff N x (i + 1)| := by
      rw [abs_cosDiff (by omega), max_eq_left (by omega), min_eq_right (by omega)]
      exact mul_le_mul (hsine _ (by omega) (by omega)) (hsine _ (by omega) (by omega))
        (by positivity) (sine_pos (by omega) (by omega)).le
    have hR : 0 ≤ R := prod_nonneg fun _ _ => abs_nonneg _
    have hSS := sineProd_mul_le_diagSum (N := N) (t := x + n) (u := N - x + n) (by omega) (by omega)
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 / N * (4 / N) by positivity)
    rw [hN2]
    linarith [mul_le_mul_of_nonneg_right hfac hR]
  by_cases hix : i = x - 1
  · subst hix
    by_cases hnN : n + x < N
    · refine hfinish _ ?_
      have h := sine_mul_prod_erase_cosDiff hx0 n hnx hnN
      have hSS := sineProd_mul_le_diagSum (N := N) (t := x + n) (u := n - x) (by omega) (by omega)
      set R := ∏ j ∈ (range n).erase (x - 1), cosDiff N x (j + 1)
      have hss : (4 / (N : ℝ)) * (4 / N) ≤ sine N x * sine N (2 * x) :=
        mul_le_mul (hsine x hx0 (by omega)) (hsine _ (by omega) (by omega)) (by positivity)
          (sine_pos hx0 (by omega)).le
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 / N * (4 / N) by positivity)
      rw [hN2]
      linarith [mul_le_mul_of_nonneg_right hss (abs_nonneg R)]
    by_cases h2x : 2 * x = N
    · -- the first order term vanishes
      have hzero : TrivSqZeroExt.snd (dualEval N (habiroFactor a (x - 1))) = 0 := by
        have hxx : x - 1 + 1 = x := by omega
        have hmod : a % N = x := by
          have h := hx
          rw [colourDist] at h
          omega
        have h1 : Real.sin (2 * Real.pi * x / N) = 0 := by
          rw [show 2 * Real.pi * (x : ℝ) / N = Real.pi by
            rw [show (N : ℝ) = 2 * x by exact_mod_cast h2x.symm]
            have : (x : ℝ) ≠ 0 := by exact_mod_cast hx0.ne'
            field_simp, Real.sin_pi]
        have h2 : Real.sin (2 * Real.pi * a / N) = 0 := by
          conv_lhs => rw [← Nat.mod_add_div a N, hmod]
          push_cast
          rw [show 2 * Real.pi * ((x : ℝ) + N * ((a / N : ℕ) : ℝ)) / N =
            2 * Real.pi * x / N + ((a / N : ℕ) : ℝ) * (2 * Real.pi) by field_simp,
            Real.sin_add_nat_mul_two_pi, h1]
        rw [snd_habiroFactor, hxx, h1, h2]
        simp
      rw [hzero, norm_zero, zero_mul]
      exact hbound
    · rw [prod_eq_zero (i := N - x - 1) (mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩) ?_,
        abs_zero, mul_zero]
      · exact hbound
      rw [show N - x - 1 + 1 = N - x by omega, cosDiff, Nat.cast_sub (by omega),
        show 2 * Real.pi * ((N : ℝ) - x) / N = 2 * Real.pi - 2 * Real.pi * x / N by field_simp,
        Real.cos_two_pi_sub, sub_self]
  · rw [prod_eq_zero (i := x - 1) (mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩)
      (by rw [show x - 1 + 1 = x by omega, cosDiff_self]), abs_zero, mul_zero]
    exact hbound

/-- The first order term of a colour that is no multiple of `N` is at most a power of `N` times
the value for the colour `N`. -/
theorem norm_snd_figureEightPoly_le (hN : 0 < N) (ha : a % N ≠ 0) (ha2 : a < 2 * N) :
    ‖TrivSqZeroExt.snd (dualEval N (figureEightPoly a))‖ ≤ 128 * (N : ℝ) ^ 5 * diagSum N := by
  rw [figureEightPoly_eq, map_sum, TrivSqZeroExt.snd_sum]
  refine (norm_sum_le _ _).trans ?_
  have hM : 0 < diagSum N := zero_lt_one.trans_le (one_le_diagSum hN)
  have hterm : ∀ n ∈ range a,
      ‖TrivSqZeroExt.snd (dualEval N (∏ i ∈ range n, habiroFactor a i))‖ ≤
        2 * N * (32 * N * ((N : ℝ) ^ 2 * diagSum N)) := by
    intro n hn
    rw [mem_range] at hn
    rw [map_prod, snd_prod]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun i hi => ?_).trans (b := ∑ _i ∈ range n,
      32 * (N : ℝ) * ((N : ℝ) ^ 2 * diagSum N)) ?_
    · rw [norm_mul, fst_prod_habiroFactor, Complex.norm_real, Real.norm_eq_abs]
      exact norm_snd_mul_prod_le hN ha ha2 hn (mem_range.1 hi)
    · rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ 2 * N by omega))
        (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  calc (a : ℝ) * (2 * N * (32 * N * ((N : ℝ) ^ 2 * diagSum N)))
      ≤ 2 * N * (2 * N * (32 * N * ((N : ℝ) ^ 2 * diagSum N))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ha2.le) (by positivity)
    _ = 128 * (N : ℝ) ^ 5 * diagSum N := by ring

end ConjectureProofs.VolumeConjecture.Cable
