import Canon.Lemmas.JonesCounting.Coordinates
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.ColouredJones
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.DualNumbers
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.WeightSymmetry
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Values

/-!
# Kashaev's invariant of a twist knot

The coloured Jones polynomial of the twist knot `J(2, 2 n)` is a sum over two colours.  Near the
root of unity of Kashaev's invariant its constant part vanishes by the symmetry of the inner sum,
and the part in the direction of `ε` is the sum `twistSum (4 n - 1)` of derivatives.

## Main results

* `KashaevVolumeConjecture.TwistKnots.eval₂_invert_colourCoeff`: the colour coefficients near the
  root of unity.
* `KashaevVolumeConjecture.TwistKnots.sum_eval₂_eq_twistSum`: the sum over the colours.
* `KashaevVolumeConjecture.TwistKnots.norm_ofLink_eq`,
  `KashaevVolumeConjecture.TwistKnots.norm_ofLink_eq_abs`: Kashaev's invariant.
-/

open Canon LaurentPolynomial Finset Complex DualNumber TrivSqZeroExt
open Canon.WhiteheadDouble
open WRT.FigureEightAsymptotics (sineProduct)
open scoped Real Manifold ComplexConjugate

noncomputable section

namespace KashaevVolumeConjecture.TwistKnots

variable {R : Type*} [CommRing R] {z : Rˣ} {N : ℕ}

/-- The product of reflected factors. -/
theorem brace_mul_brace {m : ℕ} (hm : m ≤ N) (hN : turned z N 0 ^ 2 = 0) :
    brace z m * brace z (N - m) = -turned z N m ^ 2 := by
  have h1 : (z ^ (2 * m - N : ℤ) : Rˣ) = z ^ (2 * m : ℤ) * (z ^ (N : ℤ))⁻¹ := by
    rw [← zpow_neg, ← zpow_add, sub_eq_add_neg]
  have h2 : (z ^ (N - 2 * m : ℤ) : Rˣ) = (z ^ (2 * m : ℤ))⁻¹ * z ^ (N : ℤ) := by
    rw [← zpow_neg, ← zpow_add, sub_eq_neg_add]
  have h3 : (z ^ (2 * (N - m : ℕ) : ℤ) : Rˣ) = z ^ (N : ℤ) * z ^ (N : ℤ) * (z ^ (2 * m : ℤ))⁻¹ := by
    rw [← zpow_neg, ← zpow_add, ← zpow_add, Nat.cast_sub hm]
    ring_nf
  have h4 : turned z N 0 = ((z ^ (N : ℤ))⁻¹ : Rˣ) + ((z ^ (N : ℤ) : Rˣ) : R) := by
    rw [turned, Nat.cast_zero, mul_zero, zero_sub, sub_zero, zpow_neg]
  rw [h4] at hN
  rw [brace, brace, turned, h1, h2, zpow_neg, zpow_neg, h3]
  simp only [mul_inv, inv_inv, Units.val_mul]
  have hx := (z ^ (2 * m : ℤ)).mul_inv
  have hy := (z ^ (N : ℤ)).mul_inv
  generalize ((z ^ (2 * m : ℤ) : Rˣ) : R) = x at *
  generalize (((z ^ (2 * m : ℤ))⁻¹ : Rˣ) : R) = x' at *
  generalize ((z ^ (N : ℤ) : Rˣ) : R) = y at *
  generalize (((z ^ (N : ℤ))⁻¹ : Rˣ) : R) = y' at *
  linear_combination (y ^ 2 + y' ^ 2 + 2 * y * y') * hx + hN

/-- The colour coefficients at a unit. -/
theorem eval₂_colourCoeff_mul (hN : turned z N 0 ^ 2 = 0) {c : ℕ} (hc : c < N) :
    eval₂ (Int.castRingHom R) z (colourCoeff N c) * ∏ m ∈ range c, brace z (m + 1) =
      ((z ^ ((c : ℤ) * (c + 1) - 2 * N * c - 2 * (N - 1)) : Rˣ) : R) *
        ∑ i ∈ range (N - c), ((z ^ (-(4 * N * i) : ℤ) : Rˣ) : R) *
          ∏ m ∈ range c, -turned z N (i + m + 1) ^ 2 := by
  have hv : Units.map (eval₂ (Int.castRingHom R) z : ℤ[T;T⁻¹] →* R) squareUnit = z ^ (2 : ℤ) :=
    Units.ext (eval₂_T _ _ _)
  have hbrace : ∀ n : ℕ, qBrace (z ^ (2 : ℤ)) n = brace z n := fun n => by
    rw [qBrace, brace, ← zpow_mul, ← zpow_mul, mul_neg]
  have hc' : ∏ m ∈ range c, brace z (m + 1) = qBraceProd (z ^ (2 : ℤ)) c c := by
    rw [qBraceProd, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [← hbrace]
    congr 1
    omega
  rw [colourCoeff, map_mul, eval₂_T, mul_assoc, map_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  have hi := mem_range.1 hi
  have h1 := qBraceProd_eq_qBinom_mul (z ^ (2 : ℤ)) (c + i) c
  rw [← qBinom_symm _ (Nat.le_add_right c i), Nat.add_sub_cancel_left] at h1
  rw [map_mul, map_mul, eval₂_T, map_qBinom, map_qBraceProd, hv, hc', mul_assoc, mul_assoc,
    mul_comm (qBraceProd _ _ _) (qBraceProd _ _ _), ← mul_assoc (qBinom _ _ _), ← h1]
  refine congrArg _ ?_
  rw [qBraceProd, ← prod_range_reflect, qBraceProd, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [← brace_mul_brace (by omega) hN, ← hbrace, ← hbrace]
  congr 2 <;> omega

/-- The symmetric factor is invariant under the inversion of the variable. -/
theorem turned_inv (m : ℕ) : turned z⁻¹ N m = turned z N m := by
  rw [turned, turned, inv_zpow', inv_zpow', neg_sub, neg_sub, add_comm]

/-- The antisymmetric factor changes its sign under the inversion of the variable. -/
theorem brace_inv (m : ℕ) : brace z⁻¹ m = -brace z m := by
  rw [brace, brace, inv_zpow', inv_zpow', neg_neg, neg_sub]

/-- The symmetric factor at zero has square zero. -/
theorem turned_zero_sq (hN : N ≠ 0) : turned (dualUnit N) N 0 ^ 2 = 0 := by
  have h : (turned (dualUnit N) N 0).fst = 0 := by
    rw [fst_turned hN]
    simp
  ext <;> simp [pow_two, h]

/-- The value of the antisymmetric factor does not vanish between `0` and `N`. -/
theorem fst_brace_ne_zero {m : ℕ} (h0 : 0 < m) (hm : m < N) : (brace (dualUnit N) m).fst ≠ 0 := by
  rw [brace_eq_turned h0 hm, fst_mul, fst_mul, fst_inl]
  simpa [nearOne] using fst_turned_ne_zero h0 hm

/-- The inverted colour coefficients near the root of unity. -/
theorem eval₂_invert_colourCoeff {c : ℕ} (hc : c < N) :
    eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) (invert (colourCoeff N c)) =
      dualExp N (2 * (N - 1) + 2 * N * c - c * (c + 1)) * ∑ i ∈ range (N - c),
        dualExp N (4 * N * i) * ((∏ m ∈ range c, turned (dualUnit N) N (i + m + 1) ^ 2) *
          ∏ m ∈ range c, (brace (dualUnit N) (m + 1))⁻¹) := by
  have h := eval₂_colourCoeff_mul (z := (dualUnit N)⁻¹)
    (by rw [turned_inv, turned_zero_sq (by omega)]) hc
  simp only [turned_inv, brace_inv, prod_neg, card_range, inv_zpow', val_dualUnit_zpow] at h
  have hD : (∏ m ∈ range c, brace (dualUnit N) (m + 1)) *
      ∏ m ∈ range c, (brace (dualUnit N) (m + 1))⁻¹ = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun m hm => ?_
    have := mem_range.1 hm
    exact TrivSqZeroExt.mul_inv_cancel (fst_brace_ne_zero (by omega) (by omega))
  have hs : ((-1) ^ c * (-1) ^ c : ℂ[ε]) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have e : ∀ i : ℕ, dualExp N ((-(-(4 * N * i)) : ℤ) : ℂ) = dualExp N (4 * N * i) := fun i => by
    push_cast
    rw [neg_neg]
  have e' : dualExp N ((-((c : ℤ) * (c + 1) - 2 * N * c - 2 * (N - 1)) : ℤ) : ℂ) =
      dualExp N (2 * (N - 1) + 2 * N * c - c * (c + 1)) := by
    push_cast
    ring_nf
  rw [e'] at h
  simp only [e] at h
  rw [LaurentPolynomial.eval₂_invert]
  have h1 : ∑ i ∈ range (N - c), dualExp N (4 * N * i) *
      ((-1) ^ c * ∏ m ∈ range c, turned (dualUnit N) N (i + m + 1) ^ 2) = (-1) ^ c *
        ∑ i ∈ range (N - c), dualExp N (4 * N * i) *
          ∏ m ∈ range c, turned (dualUnit N) N (i + m + 1) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h1] at h
  simp only [← mul_assoc]
  rw [← sum_mul]
  generalize (∏ m ∈ range c, (brace (dualUnit N) (m + 1))⁻¹) = D' at *
  generalize (∏ m ∈ range c, brace (dualUnit N) (m + 1)) = D at *
  generalize ((-1) ^ c : ℂ[ε]) = s at *
  linear_combination s * D' * h - eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N)⁻¹ (colourCoeff N c) *
    (hD + D * D' * hs) + dualExp N (2 * (N - 1) + 2 * N * c - c * (c + 1)) * D' *
      (∑ i ∈ range (N - c), dualExp N (4 * N * i) *
          ∏ m ∈ range c, turned (dualUnit N) N (i + m + 1) ^ 2) * hs

/-- The value of the product of the symmetric factors is a product of sines. -/
theorem fst_prod_turned (hN : N ≠ 0) (n : ℕ) :
    (∏ m ∈ range n, turned (dualUnit N) N (m + 1)).fst = sineProduct (2 * N) n := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [← fstHom_apply ℂ, map_prod, sineProduct, ofReal_prod]
  refine prod_congr rfl fun m _ => ?_
  rw [fstHom_apply, fst_turned hN, show π * ((m + 1 : ℕ) : ℝ) / N = 2 * π * (m + 1) / (2 * N : ℕ) by
    push_cast
    field_simp]

/-- The constant parts are the weights. -/
theorem fst_dualTerm {c i : ℕ} (h : c + i < N) :
    (dualTerm N c i).fst = N ^ 2 * colourWeight N c i (N - 1 - c - i) := by
  have hN : N ≠ 0 := by omega
  set S : ℕ → ℂ := fun n => sineProduct (2 * N) n with hS
  have hS0 : ∀ n < N, S n ≠ 0 := fun n hn => ofReal_ne_zero.2 (sineProduct_pos hn).ne'
  have h1 : (∏ l ∈ range i, turned (dualUnit N) N (c + l + 1)).fst = S (c + i) / S c := by
    have h2 := congrArg fst (prod_range_add (fun m => turned (dualUnit N) N (m + 1)) c i)
    rw [fst_mul, fst_prod_turned hN, fst_prod_turned hN] at h2
    rw [eq_div_iff (hS0 c (by omega)), mul_comm, ← h2]
  have h2 : (∏ l ∈ range i, (brace (dualUnit N) (l + 1))⁻¹).fst = (-I) ^ i / S i := by
    have h3 : (∏ l ∈ range i, (turned (dualUnit N) N (l + 1))⁻¹).fst = (S i)⁻¹ := by
      change _ = ((sineProduct (2 * N) i : ℝ) : ℂ)⁻¹
      rw [← fst_prod_turned hN, ← fstHom_apply ℂ, ← fstHom_apply ℂ, map_prod, map_prod,
        ← prod_inv_distrib]
      exact prod_congr rfl fun l _ => fst_inv _
    rw [prod_inv_brace (by omega), fst_mul, fst_mul, fst_inl, h3, nearOne, fst_add, fst_inl,
      fst_inr, add_zero, mul_one, div_eq_mul_inv]
  have h3 : S (c + i) * S (N - 1 - c - i) = N := by
    rw [hS, Nat.sub_sub (N - 1), ← ofReal_mul, sineProduct_mul_reflect h, ofReal_natCast]
  have h4 := hS0 c (by omega)
  have h5 := hS0 i (by omega)
  have h6 := hS0 (N - 1 - c - i) (by omega)
  have h7 : ((-1) ^ i * ((-I) ^ i) ^ 2 : ℂ) = 1 := by
    rw [← pow_mul, mul_comm i 2, pow_mul, neg_sq, I_sq, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [dualTerm, colourTerm, Pi.inv_apply]
  rw [fst_mul, fst_mul, prod_pow, prod_mul_distrib, fst_pow, fst_pow, fst_mul, h1, h2,
    fst_prod_turned hN, colourWeight, fst_neg, fst_one]
  push_cast
  change S c * _ = N ^ 2 * (S c * (S i * S (N - 1 - c - i)) ^ 2)⁻¹
  field_simp
  linear_combination S (c + i) ^ 2 * S (N - 1 - c - i) ^ 2 * h7 +
    (S (c + i) * S (N - 1 - c - i) + N) * h3

/-- The exponents of the terms. -/
theorem dualExp_mul_dualExp (hN : N ≠ 0) (n : ℤ) (c i : ℕ) :
    dualExp N (2 * (N - 1) + 2 * N * c - c * (c + 1)) * dualExp N (4 * N * i) *
        dualExp N (4 * c * (c + 1) * n) * inl ((-I) ^ c) =
      dualExp N (2 * (N - 1)) * dualExp N (-((4 * n - 1) * (c * (N - 1 - c)))) *
        nearOne (N * (c * (4 * n + 1) + 4 * i)) := by
  have h := dualExp_natCast_mul hN (c * (4 * n + 1) + 4 * i)
  have hI : I ^ (c * (4 * n + 1) + 4 * i : ℤ) * (-I) ^ c = 1 := by
    rw [show (c * (4 * n + 1) + 4 * i : ℤ) = 4 * (c * n + i) + c by ring, zpow_add₀ I_ne_zero,
      zpow_mul, zpow_natCast, mul_assoc, ← mul_pow, mul_neg, I_mul_I, neg_neg, one_pow, mul_one]
    norm_num [zpow_ofNat]
  push_cast at h
  rw [← dualExp_add, ← dualExp_add, ← dualExp_add, show (2 * (N - 1) + 2 * N * c - c * (c + 1) +
    4 * N * i + 4 * c * (c + 1) * n : ℂ) = 2 * (N - 1) + -((4 * n - 1) * (c * (N - 1 - c))) +
      N * (c * (4 * n + 1) + 4 * i) by ring, dualExp_add, h, mul_assoc, mul_right_comm (inl _),
    ← inl_mul, hI, inl_one, one_mul]

/-- The factor of the outer colour. -/
theorem fst_brace (hN : N ≠ 0) (m : ℕ) :
    (brace (dualUnit N) m).fst = 2 * I * Complex.sin (π * m / N) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [brace_dualUnit, fst_sub, fst_dualExp, fst_dualExp, Complex.sin,
    show (2 * m : ℂ) * (π * I / (2 * N)) = π * m / N * I by field_simp,
    show (-(2 * m) : ℂ) * (π * I / (2 * N)) = -(π * m / N) * I by field_simp]
  linear_combination (cexp (π * m / N * I) - cexp (-(π * m / N) * I)) * I_sq

/-- The reflected factor of the outer colour. -/
theorem brace_add_brace_reflect {c : ℕ} (hc : c < N) :
    brace (dualUnit N) (2 * c + 1) + brace (dualUnit N) (2 * (N - 1 - c) + 1) =
      inr (8 * N * Complex.cos (π * (2 * c + 1) / N)) := by
  have hN : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 := dualExp_natCast_mul hN 4
  have h2 := dualExp_natCast_mul hN (-4)
  have h3 : ((2 * (N - 1 - c) + 1 : ℕ) : ℂ) = 2 * N - (2 * c + 1) := by
    rw [show 2 * (N - 1 - c) + 1 = 2 * N - (2 * c + 1) by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [zpow_neg, show I ^ (4 : ℤ) = 1 from I_pow_four, inv_one, inl_one, one_mul] at h2
  rw [show I ^ (4 : ℤ) = 1 from I_pow_four, inl_one, one_mul] at h1
  push_cast at h1 h2
  rw [brace_dualUnit, brace_dualUnit, h3,
    show (2 * (2 * N - (2 * c + 1)) : ℂ) = -(2 * (2 * c + 1)) + N * 4 by ring, dualExp_add, h1,
    show -(-(2 * (2 * c + 1)) + N * 4 : ℂ) = 2 * (2 * c + 1) + N * -4 by ring, dualExp_add, h2,
    mul_nearOne, mul_nearOne, fst_dualExp, fst_dualExp, Complex.cos,
    show (2 * (2 * c + 1) : ℂ) * (π * I / (2 * N)) = π * (2 * c + 1) / N * I by field_simp,
    show (-(2 * (2 * c + 1)) : ℂ) * (π * I / (2 * N)) = -(π * (2 * c + 1) / N) * I by field_simp]
  push_cast
  ext
  · simp
  · simp only [snd_add, snd_sub, snd_inr]
    ring

/-- The sum of the symmetric parts. -/
theorem sum_mul_brace {X : ℕ → ℂ[ε]} (hX : ∀ c < N, X (N - 1 - c) = X c) :
    ∑ c ∈ range N, X c * brace (dualUnit N) (2 * c + 1) =
      inr (∑ c ∈ range N, (X c).fst * (4 * N * Complex.cos (π * (2 * c + 1) / N))) := by
  have h1 := sum_range_reflect (fun c => X c * brace (dualUnit N) (2 * c + 1)) N
  have h2 : ∑ c ∈ range N, X c * brace (dualUnit N) (2 * c + 1) +
      ∑ c ∈ range N, X (N - 1 - c) * brace (dualUnit N) (2 * (N - 1 - c) + 1) =
        inr (∑ c ∈ range N, (X c).fst * (8 * N * Complex.cos (π * (2 * c + 1) / N))) := by
    rw [← sum_add_distrib, ← inrHom_apply ℂ, map_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [hX c (mem_range.1 hc), ← mul_add, brace_add_brace_reflect (mem_range.1 hc)]
    ext
    · simp
    · simp [mul_comm]
  rw [h1, ← two_mul] at h2
  have h3 : (2 : ℂ[ε]) * inl 2⁻¹ = 1 := by
    rw [← one_add_one_eq_two, ← inl_one, ← inl_add, ← inl_mul, one_add_one_eq_two,
      mul_inv_cancel₀ two_ne_zero, inl_one]
  have h4 : (inl 2⁻¹ : ℂ[ε]) *
      inr (∑ c ∈ range N, (X c).fst * (8 * N * Complex.cos (π * (2 * c + 1) / N))) =
        inr (∑ c ∈ range N, (X c).fst * (4 * N * Complex.cos (π * (2 * c + 1) / N))) := by
    rw [inl_mul_inr, smul_eq_mul, mul_sum]
    exact congrArg inr (sum_congr rfl fun c _ => by ring)
  rw [← h4, ← h2]
  linear_combination -(∑ c ∈ range N, X c * brace (dualUnit N) (2 * c + 1)) * h3

/-- The direction of the terms. -/
def slope (n : ℤ) (N c i : ℕ) : ℂ :=
  N * (c * (4 * n + 1) + 4 * i) + I * N * (cotSum N c - 2 * cotSum N i)

/-- **The sum over the colours near the root of unity.** -/
theorem sum_eval₂_colourCoeff (hN : N ≠ 0) (n : ℤ) : ∑ c ∈ range N,
    eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) (invert (colourCoeff N c)) *
      (dualExp N (4 * c * (c + 1) * n) * brace (dualUnit N) (2 * c + 1)) =
    dualExp N (2 * (N - 1)) * ∑ c ∈ range N, dualExp N (-((4 * n - 1) * (c * (N - 1 - c)))) *
      brace (dualUnit N) (2 * c + 1) * ∑ i ∈ range (N - c),
        (dualTerm N c i + inr ((dualTerm N c i).fst * slope n N c i)) := by
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [eval₂_invert_colourCoeff hc]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have h1 := dualExp_mul_dualExp hN n c i
  rw [← mul_nearOne, slope, nearOne_add, prod_turned_mul_prod_inv (by omega)]
  linear_combination dualTerm N c i * brace (dualUnit N) (2 * c + 1) *
    nearOne (I * N * (cotSum N c - 2 * cotSum N i)) * h1

/-- The sum over the inner colours near the root of unity. -/
theorem colourSum_dualUnit (N c : ℕ) : colourSum (dualUnit N) N (brace (dualUnit N))⁻¹ c =
    ∑ i ∈ range (N - c), dualTerm N c i :=
  rfl

/-- The constant part of the symmetric sum. -/
theorem fst_colourSum {c : ℕ} :
    (colourSum (dualUnit N) N (brace (dualUnit N))⁻¹ c).fst =
      ((N ^ 2 * ∑ i ∈ range (N - c), colourWeight N c i (N - 1 - c - i) : ℝ) : ℂ) := by
  rw [colourSum_dualUnit, ← fstHom_apply ℂ, map_sum, mul_sum, ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [fstHom_apply, fst_dualTerm (by omega)]
  push_cast
  rfl

/-- The symmetry near the root of unity. -/
theorem colourSum_dualUnit_reflect {c : ℕ} (hc : c < N) :
    colourSum (dualUnit N) N (brace (dualUnit N))⁻¹ (N - 1 - c) =
      colourSum (dualUnit N) N (brace (dualUnit N))⁻¹ c := by
  have hpos : ∀ k < N, 0 < N ^ 2 * ∑ i ∈ range (N - k), colourWeight N k i (N - 1 - k - i) :=
    fun k hk => by
      have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      refine mul_pos (by positivity) (sum_pos (fun i hi => ?_) ⟨0, mem_range.2 (by omega)⟩)
      have := mem_range.1 hi
      exact inv_pos.2 (mul_pos (sineProduct_pos hk) (pow_pos (mul_pos (sineProduct_pos (by omega))
        (sineProduct_pos (by omega))) 2))
  refine colourSum_reflect ?_ (turned_zero_sq (by omega))
    (fun j h0 hj => TrivSqZeroExt.mul_inv_cancel (fst_brace_ne_zero h0 hj))
    (fun m h0 hm => isUnit_iff_isUnit_fst.2 (fst_turned_ne_zero h0 hm).isUnit)
    (fun k hk => isUnit_iff_isUnit_fst.2 ?_) (isUnit_iff_isUnit_fst.2 ?_) hc
  · rw [← one_add_one_eq_two, isUnit_iff_isUnit_fst, fst_add, fst_one, one_add_one_eq_two]
    exact (two_ne_zero (α := ℂ)).isUnit
  · rw [fst_colourSum]
    exact (ofReal_ne_zero.2 (hpos k hk).ne').isUnit
  · rw [fst_add, fst_colourSum, fst_colourSum, ← ofReal_add]
    exact (ofReal_ne_zero.2 (add_pos (hpos 0 (by omega)) (hpos (N - 1) (by omega))).ne').isUnit

/-- The inner colours may be exchanged. -/
theorem sum_colourWeight_mul_sub {c : ℕ} (hc : c < N) (g : ℕ → ℂ) : ∑ i ∈ range (N - c),
    colourWeight N c i (N - 1 - c - i) * (g i - g (N - 1 - c - i)) = 0 := by
  have h := sum_range_reflect
    (fun i => colourWeight N c i (N - 1 - c - i) * (g i - g (N - 1 - c - i))) (N - c)
  have h1 : ∀ i ∈ range (N - c), colourWeight N c (N - c - 1 - i) (N - 1 - c - (N - c - 1 - i)) *
      (g (N - c - 1 - i) - g (N - 1 - c - (N - c - 1 - i))) =
        -(colourWeight N c i (N - 1 - c - i) * (g i - g (N - 1 - c - i))) := fun i hi => by
    have := mem_range.1 hi
    rw [show N - 1 - c - (N - c - 1 - i) = i by omega, show N - c - 1 - i = N - 1 - c - i by omega,
      colourWeight, colourWeight, mul_comm (sineProduct (2 * N) i)]
    ring
  rw [sum_congr rfl h1, sum_neg_distrib] at h
  exact self_eq_neg.1 h.symm

/-- The derivative as the sum of the twist knots. -/
theorem sum_slope (hN : N ≠ 0) (n : ℤ) : ∑ c ∈ range N,
    cexp (-((4 * n - 1) * (c * (N - 1 - c))) * (π * I / (2 * N))) *
      ((∑ i ∈ range (N - c), (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i)) *
          (4 * N * Complex.cos (π * (2 * c + 1) / N)) + 2 * I * Complex.sin (π * (2 * c + 1) / N) *
        ∑ i ∈ range (N - c), (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i) * slope n N c i) =
    cexp (-((4 * n - 1) * (N - 1) ^ 2 * (π * I) / (8 * N))) * (-(2 * N ^ 3 / π)) *
      twistSum (4 * n - 1) N := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h0 := sum_colourWeight_mul_twistPhase (4 * n - 1) N
  set κ := cexp (-((4 * n - 1) * (N - 1) ^ 2 * (π * I) / (8 * N))) with hκ
  set K : ℂ := (4 * n - 1) * N * (N - 1) / 2 + 2 * N * (N - 1) with hK
  have h1 : κ * (-(2 * N ^ 3 / π)) * twistSum (4 * n - 1) N =
      κ * (-(2 * N ^ 3 / π)) * twistSum (4 * n - 1) N - 2 * I * K * N ^ 2 * κ *
        ∑ c ∈ range N, ∑ i ∈ range (N - c), colourWeight N c i (N - 1 - c - i) *
          twistPhase (4 * n - 1 : ℝ) N (colour N c) := by
    rw [h0, mul_zero, sub_zero]
  rw [h1, twistSum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  have hu : (colour N c : ℂ) = (2 * c + 1) / (2 * N) - 1 / 2 := by
    rw [colour]
    push_cast
    rfl
  have hcos : Complex.cos (π * (2 * c + 1) / N) = -Complex.cos (2 * π * colour N c) := by
    rw [hu, ← Complex.cos_add_pi]
    congr 1
    field_simp
    ring
  have hsin : Complex.sin (π * (2 * c + 1) / N) = -Complex.sin (2 * π * colour N c) := by
    rw [hu, ← Complex.sin_add_pi]
    congr 1
    field_simp
    ring
  have hexp : cexp (-((4 * n - 1) * (c * (N - 1 - c))) * (π * I / (2 * N))) =
      κ * cexp (I * π * (4 * n - 1 : ℝ) * N * (colour N c : ℂ) ^ 2 / 2) := by
    rw [hκ, ← Complex.exp_add, hu]
    congr 1
    push_cast
    field_simp
    ring
  have hslope : ∑ i ∈ range (N - c), (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i) *
      slope n N c i = ∑ i ∈ range (N - c), (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i) *
        ((4 * n - 1) * N ^ 2 * colour N c + K +
          I * N * (cotSum N c - cotSum N i - cotSum N (N - 1 - c - i))) := by
    have h2 := sum_colourWeight_mul_sub hc fun i => 2 * i - I * cotSum N i
    rw [← sub_eq_zero, ← sum_sub_distrib, ← mul_zero ((N : ℂ) ^ 3), ← h2, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have h3 : ((N - 1 - c - i : ℕ) : ℂ) = N - 1 - c - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [slope, h3, hu, hK]
    field_simp
    ring
  rw [hcos, hsin, hexp, hslope, sum_mul, mul_sum, ← sum_add_distrib, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [(hasDerivAt_twistPhase _ N _).deriv, twistPhase]
  push_cast
  generalize cexp (I * π * (4 * n - 1) * N * (colour N c : ℂ) ^ 2 / 2) = E
  field_simp
  linear_combination -(2 * κ * E * colourWeight N c i (N - 1 - c - i) * N *
    Complex.sin (2 * π * colour N c) *
      (cotSum N c - cotSum N i - cotSum N (N - 1 - c - i))) * I_sq

/-- The sum near the root of unity is the sum of the twist knots. -/
theorem sum_eval₂_eq_twistSum (hN : N ≠ 0) (n : ℤ) : ∑ c ∈ range N,
    eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) (invert (colourCoeff N c)) *
      (dualExp N (4 * c * (c + 1) * n) * brace (dualUnit N) (2 * c + 1)) =
    dualExp N (2 * (N - 1)) * inr (cexp (-((4 * n - 1) * (N - 1) ^ 2 * (π * I) / (8 * N))) *
      (-(2 * N ^ 3 / π)) * twistSum (4 * n - 1) N) := by
  rw [sum_eval₂_colourCoeff hN, ← sum_slope hN]
  refine congrArg _ ?_
  set Λ : ℕ → ℂ[ε] := fun c => dualExp N (-((4 * n - 1) * (c * (N - 1 - c)))) with hΛ
  set S : ℕ → ℂ[ε] := colourSum (dualUnit N) N (brace (dualUnit N))⁻¹ with hS
  have h1 := sum_mul_brace (N := N) (X := fun c => Λ c * S c) fun c hc => by
    have h2 : ((N - 1 - c : ℕ) : ℂ) = N - 1 - c := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    simp only [hΛ, hS]
    rw [colourSum_dualUnit_reflect hc, h2]
    ring_nf
  have h3 : ∀ c ∈ range N, Λ c * brace (dualUnit N) (2 * c + 1) * ∑ i ∈ range (N - c),
      (dualTerm N c i + inr ((dualTerm N c i).fst * slope n N c i)) =
        Λ c * S c * brace (dualUnit N) (2 * c + 1) +
          inr ((Λ c).fst * (2 * I * Complex.sin (π * (2 * c + 1) / N) * ∑ i ∈ range (N - c),
            (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i) * slope n N c i)) := fun c _ => by
    have h4 : ∑ i ∈ range (N - c), (inr ((dualTerm N c i).fst * slope n N c i) : ℂ[ε]) =
        inr (∑ i ∈ range (N - c),
          (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i) * slope n N c i) := by
      rw [← inrHom_apply ℂ, map_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [inrHom_apply, fst_dualTerm (by omega)]
    have h5 := fst_brace hN (2 * c + 1)
    push_cast at h5
    rw [sum_add_distrib, ← colourSum_dualUnit, h4, mul_add, mul_right_comm (Λ c), ← h5]
    refine congrArg _ ?_
    ext
    · simp
    · simp [mul_comm, mul_assoc]
  rw [sum_congr rfl h3, sum_add_distrib, h1, ← inrHom_apply ℂ, ← inrHom_apply ℂ, map_sum,
    ← sum_add_distrib, map_sum]
  refine sum_congr rfl fun c _ => ?_
  have h6 : (S c).fst =
      ∑ i ∈ range (N - c), (N : ℂ) ^ 2 * colourWeight N c i (N - 1 - c - i) := by
    rw [hS, fst_colourSum, mul_sum]
    push_cast
    rfl
  rw [inrHom_apply, inrHom_apply, ← inr_add, fst_mul, h6, hΛ, fst_dualExp, mul_assoc, ← mul_add]

/-- The quantum integers near the root of unity. -/
theorem eval₂_bracketQInt_mul (m : ℕ) :
    eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) (bracketQInt m) * brace (dualUnit N) 1 =
      brace (dualUnit N) m := by
  set u : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 2).unit with hu
  have hz : ∀ z : ℤ, eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) ((u ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((dualUnit N ^ (2 * z) : ℂ[ε]ˣ) : ℂ[ε]) := fun z => by
    have h1 : Units.map (eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) : ℤ[T;T⁻¹] →* ℂ[ε]) u =
        dualUnit N ^ (2 : ℤ) := Units.ext (eval₂_T _ _ _)
    rw [zpow_mul, ← h1, ← map_zpow]
    rfl
  have h := congrArg (eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N)) (sub_inv_mul_qInt u m)
  have h1 := hz 1
  rw [zpow_one] at h1
  have h2 := hz (-1)
  rw [zpow_neg_one] at h2
  rw [map_mul, map_sub, map_sub, hz, hz, h1, h2, mul_comm] at h
  simpa [brace, bracketQInt] using h

/-- **Kashaev's invariant of a twist knot.** -/
theorem norm_ofLink_eq {n : ℤ} (hn : n ≠ 0)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsDoubleTwist 2 (2 * n) K) (hN : N ≠ 0) :
    ‖Kashaev.ofLink K N‖ = N ^ 2 / (2 * π) * ‖twistSum (4 * n - 1) N‖ := by
  obtain ⟨L, D, hL, hD, hJ⟩ := exists_coloredJones_eq_sum hn hK
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 rfl
  obtain ⟨p, hp⟩ := Canon.LinkDiagram.bracketQInt_dvd_coloredJones hk hD.isPlanar
    (Nat.one_le_iff_ne_zero.2 hN)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set ev := eval₂ (Int.castRingHom ℂ[ε]) (dualUnit N) with hev
  have hT : ∀ z : ℤ, ev (T z) = dualExp N z := fun z => by rw [hev, eval₂_T, val_dualUnit_zpow]
  -- the two sides of the formula for the coloured Jones polynomial, times the factor `brace 1`
  have h1 : ev p * brace (dualUnit N) N = dualExp N (2 * (N - 1)) *
      inr (cexp (-((4 * n - 1) * (N - 1) ^ 2 * (π * I) / (8 * N))) * (-(2 * N ^ 3 / π)) *
        twistSum (4 * n - 1) N) := by
    rw [← sum_eval₂_eq_twistSum hN, ← eval₂_bracketQInt_mul, ← mul_assoc, mul_comm (ev p),
      ← map_mul, ← hp, hJ N hN, map_sum, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    have h2 := eval₂_bracketQInt_mul (N := N) (2 * c + 1)
    rw [map_mul, map_mul, hT, ← h2]
    push_cast
    ring
  have h3 : brace (dualUnit N) N = inr (-(4 * N) : ℂ) := by
    have h4 := dualExp_natCast_mul hN 2
    have h5 := dualExp_natCast_mul hN (-2)
    rw [zpow_neg, show I ^ (2 : ℤ) = -1 from I_sq, inv_neg, inv_one] at h5
    rw [show I ^ (2 : ℤ) = -1 from I_sq] at h4
    push_cast at h4 h5
    rw [brace_dualUnit, mul_comm, h4, ← mul_neg, h5, nearOne, nearOne]
    ext
    · simp
    · simp
      ring
  have h6 := congrArg snd h1
  rw [h3] at h6
  simp only [DualNumber.snd_mul, snd_inr, fst_inr, fst_dualExp, mul_zero, add_zero] at h6
  have h7 : eval₂ (Int.castRingHom ℂ) (Units.mk0 (cexp (2 * π * I / N / 4)) (exp_ne_zero _)) p =
      (ev p).fst := by
    rw [← fstHom_apply ℂ]
    refine (congrArg₂ (fun f x => eval₂ f x p) (RingHom.ext_int _ _) (Units.ext ?_)).trans
      (JonesCounting.map_eval₂ (Int.castRingHom ℂ[ε]) (fstHom ℂ ℂ ℂ : ℂ[ε] →+* ℂ) _ p).symm
    change _ = (dualExp N 1).fst
    rw [fst_dualExp, Units.val_mk0]
    congr 1
    field_simp
    norm_num
  have h8 : ‖cexp (2 * (N - 1) * (π * I / (2 * N)))‖ = 1 := by
    rw [show (2 * (N - 1) * (π * I / (2 * N)) : ℂ) = ((π * (N - 1) / N : ℝ) : ℂ) * I by
      push_cast
      field_simp, norm_exp_ofReal_mul_I]
  have h9 : ‖cexp (-((4 * n - 1) * (N - 1) ^ 2 * (π * I) / (8 * N)))‖ = 1 := by
    rw [show (-((4 * n - 1) * (N - 1) ^ 2 * (π * I) / (8 * N)) : ℂ) =
        ((-((4 * n - 1) * (N - 1) ^ 2 * π / (8 * N)) : ℝ) : ℂ) * I by
      push_cast
      field_simp, norm_exp_ofReal_mul_I]
  have h10 := congrArg norm h6
  have hπ := Real.pi_pos
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h8, h9, one_mul, one_mul, norm_neg, norm_neg,
    norm_mul, norm_div, norm_mul, norm_pow, norm_natCast, norm_real, Real.norm_eq_abs,
    abs_of_pos hπ] at h10
  rw [Kashaev.ofLink_eq_reducedColoredJonesValue hL hD hN,
    Canon.LinkDiagram.reducedColoredJonesValue_eq_eval hk (Nat.one_le_iff_ne_zero.2 hN)
      (hp.trans (mul_comm _ p)), h7]
  norm_num at h10
  field_simp at h10 ⊢
  linarith

/-- Opposite twists give conjugate sums. -/
theorem twistSum_neg (B : ℝ) (N : ℕ) : twistSum (-B) N = conj (twistSum B N) := by
  rw [twistSum, twistSum, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [(hasDerivAt_twistPhase _ N _).deriv, (hasDerivAt_twistPhase _ N _).deriv, twistPhase,
    twistPhase]
  simp [← exp_conj, ← sin_conj, ← cos_conj, map_ofNat]

/-- Kashaev's invariant of a twist knot up to mirror images. -/
theorem norm_ofLink_eq_abs {n : ℤ} (hn : n ≠ 0)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsDoubleTwist 2 (2 * n) K) (hN : N ≠ 0) :
    ‖Kashaev.ofLink K N‖ = N ^ 2 / (2 * π) * ‖twistSum |4 * (n : ℝ) - 1| N‖ := by
  rw [norm_ofLink_eq hn hK hN]
  obtain h | h := abs_choice (4 * (n : ℝ) - 1)
  · rw [h]
  · rw [h, twistSum_neg, RCLike.norm_conj]

end KashaevVolumeConjecture.TwistKnots
