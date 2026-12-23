import Canon.QHolonomic.AJConjecture.Proofs.SquareKnot.Independence

/-!
# The double root of the recurrences of a product of mirror sequences at `t = 1`

Let `F`, `G` be a mirror pair of sequences with the recurrences of the trefoils and `H = F G`.
The values `H (n + j)` are combinations of `H n`, `F n`, `G n` and `1` with coefficients
`∏ M ^ 6`, `coefF j`, `coefG j`, `coefOne j`, polynomials in `M`. These coefficients are
independent, so every recurrence of `H` makes four exact combinations vanish. Three of them
show that the recurrence at `t = 1` vanishes at `L = 1` and at the two other classical roots; the
fourth one, whose value at `t = 1` is identically zero, gives after division by `t - 1` that the
derivative in `L` vanishes at `L = 1` as well.
-/

open Polynomial
open scoped LaurentPolynomial

namespace ConjectureProofs.AJ

/-- The common factor of the expansion of `H (n + j)`: the product of the `M ^ 6`. -/
noncomputable def coefH : ℕ → Scal[X]
  | 0 => 1
  | j + 1 => X ^ 6 * shift (coefH j)

/-- The coefficient of `F n` in the expansion of `H (n + j)`. -/
noncomputable def coefF : ℕ → Scal[X]
  | 0 => 0
  | j + 1 => Polynomial.C (LaurentPolynomial.T (-6)) * (shift (coefH j) * beta - shift (coefF j))

/-- The coefficient of `G n` in the expansion of `H (n + j)`. -/
noncomputable def coefG : ℕ → Scal[X]
  | 0 => 0
  | j + 1 => -(Polynomial.C (LaurentPolynomial.T 6) * X ^ 6 *
      (shift (coefH j) * beta + X ^ 6 * shift (coefG j)))

/-- The constant term in the expansion of `H (n + j)`. -/
noncomputable def coefOne : ℕ → Scal[X]
  | 0 => 0
  | j + 1 => -(shift (coefH j) * beta * beta) + shift (coefF j) * beta -
      shift (coefG j) * X ^ 6 * beta + shift (coefOne j) * X ^ 6

/-- The sum `1 + t + ⋯ + t ^ (k - 1)`. -/
noncomputable def geom (k : ℕ) : Scal :=
  ∑ i ∈ Finset.range k, LaurentPolynomial.T (i : ℤ)

/-- `t ^ k - 1` is `t - 1` times the sum. -/
theorem T_sub_one_eq (k : ℕ) :
    (LaurentPolynomial.T (k : ℤ) : Scal) - 1 = (LaurentPolynomial.T 1 - 1) * geom k := by
  induction k with
  | zero => simp [geom, LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [geom, Finset.sum_range_succ, ← geom, mul_add, ← ih]
    push_cast
    rw [LaurentPolynomial.T_add]
    ring

/-- `t ^ (-k) - 1` is `t - 1` times minus `t ^ (-k)` times the sum. -/
theorem T_neg_sub_one_eq (k : ℕ) : (LaurentPolynomial.T (-(k : ℤ)) : Scal) - 1 =
    (LaurentPolynomial.T 1 - 1) * (-LaurentPolynomial.T (-(k : ℤ)) * geom k) := by
  have u : (LaurentPolynomial.T (-(k : ℤ)) : Scal) * LaurentPolynomial.T (k : ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  linear_combination u - LaurentPolynomial.T (-(k : ℤ)) * T_sub_one_eq k

/-- The quotient of `β - σ β` by `t - 1`. -/
noncomputable def deltaBeta : Scal[X] :=
  Polynomial.C (geom 2 - geom 12) * X ^ 5 +
    Polynomial.C (LaurentPolynomial.T (-2) * geom 2) * X

/-- The quotient by `t - 1` of the combination `(1 + M ^ 6) coefOne + β (coefF - coefG)`. -/
noncomputable def residual : ℕ → Scal[X]
  | 0 => 0
  | j + 1 => X ^ 6 * shift (residual j)
      - Polynomial.C (geom 12) * X ^ 12 * shift (coefOne j)
      + beta * beta * (Polynomial.C (-LaurentPolynomial.T (-6) * geom 6) +
          X ^ 6 * Polynomial.C (geom 6)) * shift (coefH j)
      + (Polynomial.C (LaurentPolynomial.T (-6) * geom 6) * beta + X ^ 6 * deltaBeta) *
          shift (coefF j)
      + X ^ 6 * (Polynomial.C (geom 6) * X ^ 6 * beta - deltaBeta) * shift (coefG j)

/-- `β - σ β` is `t - 1` times `deltaBeta`. -/
theorem beta_sub_shift_beta :
    beta - shift beta = Polynomial.C (LaurentPolynomial.T 1 - 1) * deltaBeta := by
  have a := congrArg (Polynomial.C (R := Scal)) (T_sub_one_eq 2)
  have b := congrArg (Polynomial.C (R := Scal)) (T_sub_one_eq 12)
  have c := congrArg (Polynomial.C (R := Scal)) (T_neg_sub_one_eq 2)
  have e5 : (LaurentPolynomial.T 2 : Scal) * LaurentPolynomial.T 2 ^ 5 =
      LaurentPolynomial.T 12 := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; rfl
  have e1 : (LaurentPolynomial.T (-2) : Scal) * LaurentPolynomial.T 2 = 1 := by
    rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  have f5 := congrArg (Polynomial.C (R := Scal)) e5
  have f1 := congrArg (Polynomial.C (R := Scal)) e1
  simp only [map_mul, map_sub, map_one, map_neg, map_pow, Nat.cast_ofNat] at a b c f5 f1
  simp only [beta, deltaBeta, map_sub, map_mul, map_pow, map_one, shift_C, shift_X]
  linear_combination X ^ 5 * a - X ^ 5 * b - X * c - X ^ 5 * f5 + X * f1

/-- The combination `(1 + M ^ 6) coefOne + β (coefF - coefG)` is divisible by `t - 1`. -/
theorem combination_eq (j : ℕ) :
    (1 + X ^ 6) * coefOne j + beta * (coefF j - coefG j) =
      Polynomial.C (LaurentPolynomial.T 1 - 1) * residual j := by
  induction j with
  | zero => simp [coefOne, coefF, coefG, residual]
  | succ j ih =>
    have ih' := congrArg shift ih
    have a := congrArg (Polynomial.C (R := Scal)) (T_sub_one_eq 6)
    have b := congrArg (Polynomial.C (R := Scal)) (T_neg_sub_one_eq 6)
    have c := congrArg (Polynomial.C (R := Scal)) (T_sub_one_eq 12)
    have e : (LaurentPolynomial.T 2 : Scal) ^ 6 = LaurentPolynomial.T 12 := by
      rw [LaurentPolynomial.T_pow]; rfl
    have hb : shift beta = beta - Polynomial.C (LaurentPolynomial.T 1 - 1) * deltaBeta := by
      rw [← beta_sub_shift_beta]; ring
    simp only [map_mul, map_sub, map_add, map_one, map_neg, map_pow, shift_C, shift_X, mul_pow,
      ← map_pow (Polynomial.C (R := Scal)), e, hb, Nat.cast_ofNat] at ih' a b c
    simp only [coefOne, coefF, coefG, residual, map_sub, map_mul, map_neg, map_one]
    linear_combination X ^ 6 * ih' - X ^ 12 * shift (coefOne j) * c
      + beta * beta * shift (coefH j) * (b + X ^ 6 * a)
      - beta * shift (coefF j) * b + X ^ 12 * beta * shift (coefG j) * a

/-- The specialisation of polynomials in `M` at `t = 1`. -/
noncomputable def atOne : Scal[X] →+* ℚ[X] :=
  Polynomial.mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1)

/-- The specialisation of a constant. -/
@[simp] theorem atOne_C (r : Scal) :
    atOne (Polynomial.C r) = Polynomial.C (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 r) := by
  simp [atOne]

/-- The specialisation of the variable. -/
@[simp] theorem atOne_X : atOne X = X := by simp [atOne]

/-- Powers of `t` are `1` at `t = 1`. -/
@[simp] theorem evalOne_T (k : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (LaurentPolynomial.T k) = 1 := by
  simp

/-- The shift is invisible at `t = 1`. -/
@[simp] theorem atOne_shift (p : Scal[X]) : atOne (shift p) = atOne p := by
  have h : atOne.comp shift = atOne := by
    apply Polynomial.ringHom_ext <;> simp
  exact congrArg (fun φ : Scal[X] →+* ℚ[X] => φ p) h

/-- The sum of the powers of `t` counts its terms at `t = 1`. -/
@[simp] theorem evalOne_geom (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (geom k) = k := by
  simp [geom]

/-- The value of `β` at `t = 1`. -/
theorem atOne_beta : atOne beta = X ^ 5 - X := by
  simp [beta]

/-- The value of `deltaBeta` at `t = 1`. -/
theorem atOne_deltaBeta : atOne deltaBeta = -10 * X ^ 5 + 2 * X := by
  simp only [deltaBeta, map_add, map_sub, map_mul, map_pow, atOne_C, atOne_X, evalOne_geom,
    evalOne_T, map_one, one_mul, map_natCast]
  norm_num

/-- The common factor at `t = 1`. -/
theorem atOne_coefH (j : ℕ) : atOne (coefH j) = (X ^ 6) ^ j := by
  induction j with
  | zero => simp [coefH]
  | succ j ih => rw [coefH, map_mul, map_pow, atOne_shift, atOne_X, ih, pow_succ' _ j]

/-- The coefficient of `F n` at `t = 1`. -/
theorem atOne_coefF (j : ℕ) :
    (1 + X ^ 6) * atOne (coefF j) = (X ^ 5 - X) * ((X ^ 6) ^ j - (-1) ^ j) := by
  induction j with
  | zero => simp [coefF]
  | succ j ih =>
    simp only [coefF, map_mul, map_sub, atOne_C, evalOne_T, map_one, atOne_shift, atOne_beta,
      atOne_coefH, one_mul, pow_succ]
    linear_combination -ih

/-- The coefficient of `G n` at `t = 1`. -/
theorem atOne_coefG (j : ℕ) :
    (1 + X ^ 6) * atOne (coefG j) = -(X ^ 5 - X) * ((X ^ 6) ^ j - (-X ^ 12) ^ j) := by
  induction j with
  | zero => simp [coefG]
  | succ j ih =>
    simp only [coefG, map_neg, map_mul, map_add, map_pow, atOne_C, evalOne_T, map_one,
      atOne_X, atOne_shift, atOne_beta, atOne_coefH, one_mul, pow_succ (X ^ 6 : ℚ[X]) j,
      pow_succ (-X ^ 12 : ℚ[X]) j]
    linear_combination -(X ^ 12) * ih

/-- The constant term at `t = 1`, through the other two. -/
theorem atOne_coefOne (j : ℕ) :
    (1 + X ^ 6) * atOne (coefOne j) = (X ^ 5 - X) * (atOne (coefG j) - atOne (coefF j)) := by
  have h := congrArg atOne (combination_eq j)
  simp only [map_add, map_mul, map_sub, map_pow, map_one, atOne_X, atOne_C, atOne_beta,
    evalOne_T, sub_self, zero_mul] at h
  linear_combination h

/-- The weight of `m ^ j` in the increment of the residual at `t = 1`. -/
noncomputable def wMain : ℚ[X] :=
  24 * X ^ 12 * (X ^ 5 - X) ^ 2 + 6 * (X ^ 5 - X) ^ 2 * (X ^ 6 - 1) * (1 + X ^ 6) ^ 2 +
    (1 + X ^ 6) * (X ^ 5 - X) * (6 * (X ^ 5 - X) + X ^ 6 * (-10 * X ^ 5 + 2 * X) -
      X ^ 6 * (6 * X ^ 6 * (X ^ 5 - X) - (-10 * X ^ 5 + 2 * X)))

/-- The weight of `(-1) ^ j` in the increment of the residual at `t = 1`. -/
noncomputable def wF : ℚ[X] :=
  -12 * X ^ 12 * (X ^ 5 - X) ^ 2 -
    (1 + X ^ 6) * (X ^ 5 - X) * (6 * (X ^ 5 - X) + X ^ 6 * (-10 * X ^ 5 + 2 * X))

/-- The weight of `(-m ^ 2) ^ j` in the increment of the residual at `t = 1`. -/
noncomputable def wG : ℚ[X] :=
  -12 * X ^ 12 * (X ^ 5 - X) ^ 2 +
    (1 + X ^ 6) * (X ^ 5 - X) * (X ^ 6 * (6 * X ^ 6 * (X ^ 5 - X) - (-10 * X ^ 5 + 2 * X)))

/-- The weight of the secular term does not vanish. -/
theorem wMain_ne_zero : wMain ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (2 : ℚ)) h
  simp [wMain] at this
  norm_num at this

/-- The residual at `t = 1`: a secular term `j m ^ j` appears. -/
theorem atOne_residual (j : ℕ) :
    X ^ 6 * (1 + X ^ 6) ^ 3 * atOne (residual j) =
      (1 + X ^ 6) * wMain * ((j : ℚ[X]) * (X ^ 6) ^ j) +
        X ^ 6 * wF * ((X ^ 6) ^ j - (-1) ^ j) + wG * ((X ^ 6) ^ j - (-X ^ 12) ^ j) := by
  induction j with
  | zero => simp [residual]
  | succ j ih =>
    have hA := atOne_coefF j
    have hB := atOne_coefG j
    have hC := atOne_coefOne j
    simp only [residual, map_add, map_sub, map_neg, map_mul, map_pow, atOne_C, atOne_X,
      atOne_shift, atOne_beta, atOne_deltaBeta, atOne_coefH, evalOne_T, evalOne_geom, map_one,
      Nat.cast_ofNat, map_ofNat, one_mul, pow_succ (X ^ 6 : ℚ[X]) j,
      pow_succ (-1 : ℚ[X]) j, pow_succ (-X ^ 12 : ℚ[X]) j, Nat.cast_succ, wMain, wF, wG] at ih ⊢
    linear_combination X ^ 6 * ih
      - 12 * X ^ 18 * (1 + X ^ 6) ^ 2 * hC
      + X ^ 6 * (1 + X ^ 6) ^ 2 *
        (6 * (X ^ 5 - X) + X ^ 6 * (-10 * X ^ 5 + 2 * X)) * hA
      + X ^ 6 * (1 + X ^ 6) ^ 2 *
        (X ^ 6 * (6 * X ^ 6 * (X ^ 5 - X) - (-10 * X ^ 5 + 2 * X))) * hB
      + 12 * X ^ 18 * (1 + X ^ 6) * (X ^ 5 - X) * (hA - hB)

namespace MirrorPair

variable {F G : ℕ → Scal} (h : MirrorPair F G)

include h

/-- The expansion of `H (n + j)`. -/
theorem expansion (j n : ℕ) : ev n (coefH j) * (F (n + j) * G (n + j)) =
    ev n (coefH j) * (F n * G n) + ev n (coefF j) * F n + ev n (coefG j) * G n +
      ev n (coefOne j) := by
  induction j generalizing n with
  | zero => simp [coefH, coefF, coefG, coefOne]
  | succ j ih =>
    have a := ih (n + 1)
    rw [show n + 1 + j = n + (j + 1) by omega] at a
    have x6 : (LaurentPolynomial.T (2 * (n : ℤ)) : Scal) ^ 6 =
        LaurentPolynomial.T (12 * (n : ℤ)) := by
      rw [LaurentPolynomial.T_pow]; congr 1; push_cast; ring
    have e : (LaurentPolynomial.T (-6) : Scal) * LaurentPolynomial.T 6 = 1 := by
      rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
    simp only [coefH, coefF, coefG, coefOne, map_neg, map_mul, map_add, map_sub, map_pow, ev_C,
      ev_X, ev_shift, x6]
    linear_combination LaurentPolynomial.T (12 * (n : ℤ)) * a
      + (ev (n + 1) (coefH j) * G (n + 1) + ev (n + 1) (coefF j)) * h.recF n
      + (ev (n + 1) (coefH j) * (-LaurentPolynomial.T (-6) * F n + ev n beta)
        + LaurentPolynomial.T (12 * (n : ℤ)) * ev (n + 1) (coefG j)) * h.recG n
      + LaurentPolynomial.T (12 * (n : ℤ)) * ev (n + 1) (coefH j) * F n * G n * e

/-- **The double root.** A recurrence `∑ γ_j(M) H (n + j) = 0` of the product `H` of the pair,
valid for large `n`, has at `t = 1` the root `L = 1` with multiplicity at least two. -/
theorem double_root (d N : ℕ) (γ : ℕ → Scal[X])
    (hγ : ∀ n, N ≤ n → ∑ j ∈ Finset.range (d + 1), ev n (γ j) * (F (n + j) * G (n + j)) = 0) :
    ∑ j ∈ Finset.range (d + 1), atOne (γ j) = 0 ∧
      ∑ j ∈ Finset.range (d + 1), (j : ℚ[X]) * atOne (γ j) = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Scal[X], ∀ j ∈ Finset.range (d + 1),
      δ j * coefH j = γ j * ∏ i ∈ Finset.range (d + 1), coefH i :=
    ⟨fun j => γ j * ∏ i ∈ (Finset.range (d + 1)).erase j, coefH i, fun j hj => by
      rw [mul_assoc, Finset.prod_erase_mul (Finset.range (d + 1)) coefH hj]⟩
  obtain ⟨h1, hA, hB, hC⟩ := h.indep₄
      (Q := ∑ j ∈ Finset.range (d + 1), δ j * coefH j)
      (Y := ∑ j ∈ Finset.range (d + 1), δ j * coefF j)
      (Z := ∑ j ∈ Finset.range (d + 1), δ j * coefG j)
      (W := ∑ j ∈ Finset.range (d + 1), δ j * coefOne j) N fun n hn => by
    simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    have e : ∀ j ∈ Finset.range (d + 1), ev n (δ j) * ev n (coefH j) * (F n * G n) +
        ev n (δ j) * ev n (coefF j) * F n + ev n (δ j) * ev n (coefG j) * G n +
          ev n (δ j) * ev n (coefOne j) =
        ev n (∏ i ∈ Finset.range (d + 1), coefH i) * (ev n (γ j) * (F (n + j) * G (n + j))) :=
      fun j hj => by
        have q := congrArg (ev n) (hδ j hj)
        rw [map_mul, map_mul (ev n) (γ j)] at q
        linear_combination -(ev n (δ j)) * h.expansion j n +
          (F (n + j) * G (n + j)) * q
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hγ n hn, mul_zero]
  have hE : ∑ j ∈ Finset.range (d + 1), δ j * residual j = 0 := by
    apply mul_left_cancel₀ (show Polynomial.C ((LaurentPolynomial.T 1 : Scal) - 1) ≠ 0 by
      rw [Ne, C_eq_zero, sub_eq_zero]
      intro q
      rw [← LaurentPolynomial.T_zero] at q
      exact one_ne_zero (T_injective q))
    rw [mul_zero, Finset.mul_sum, Finset.sum_congr rfl fun j _ => show
      Polynomial.C (LaurentPolynomial.T 1 - 1) * (δ j * residual j) =
        (1 + X ^ 6) * (δ j * coefOne j) + beta * (δ j * coefF j) - beta * (δ j * coefG j) by
        linear_combination -(δ j) * combination_eq j,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hA, hB, hC]
    ring
  -- pass to `t = 1`
  obtain ⟨Φ, hΦ, hw⟩ : ∃ Φ : ℚ[X], Φ ≠ 0 ∧ ∀ j ∈ Finset.range (d + 1),
      atOne (δ j) * (X ^ 6) ^ j = Φ * atOne (γ j) := by
    refine ⟨∏ i ∈ Finset.range (d + 1), (X ^ 6) ^ i,
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (pow_ne_zero _ X_ne_zero),
      fun j hj => ?_⟩
    have q := congrArg atOne (hδ j hj)
    rw [map_mul, map_mul, atOne_coefH, map_prod] at q
    simp only [atOne_coefH] at q
    rw [q, mul_comm]
  have s1 : ∑ j ∈ Finset.range (d + 1), atOne (γ j) = 0 := by
    have q := congrArg atOne h1
    simp only [map_sum, map_mul, map_zero, atOne_coefH] at q
    rw [Finset.sum_congr rfl hw, ← Finset.mul_sum] at q
    exact (mul_eq_zero.mp q).resolve_left hΦ
  have hb : (X ^ 5 - X : ℚ[X]) ≠ 0 := fun q => by
    have := congrArg (Polynomial.eval (2 : ℚ)) q
    simp at this
    norm_num at this
  have hm : (1 + X ^ 6 : ℚ[X]) ≠ 0 := fun q => by
    have := congrArg (Polynomial.eval (0 : ℚ)) q
    simp at this
  have sA : ∑ j ∈ Finset.range (d + 1), atOne (δ j) * ((X ^ 6) ^ j - (-1) ^ j) = 0 := by
    have q := congrArg (fun p => (1 + X ^ 6) * atOne p) hA
    simp only [map_sum, map_mul, map_zero, mul_zero, Finset.mul_sum] at q
    rw [Finset.sum_congr rfl fun j _ => show (1 + X ^ 6) * (atOne (δ j) * atOne (coefF j)) =
      (X ^ 5 - X) * (atOne (δ j) * ((X ^ 6) ^ j - (-1) ^ j)) by
        linear_combination atOne (δ j) * atOne_coefF j, ← Finset.mul_sum] at q
    exact (mul_eq_zero.mp q).resolve_left hb
  have sB : ∑ j ∈ Finset.range (d + 1), atOne (δ j) * ((X ^ 6) ^ j - (-X ^ 12) ^ j) = 0 := by
    have q := congrArg (fun p => (1 + X ^ 6) * atOne p) hB
    simp only [map_sum, map_mul, map_zero, mul_zero, Finset.mul_sum] at q
    rw [Finset.sum_congr rfl fun j _ => show (1 + X ^ 6) * (atOne (δ j) * atOne (coefG j)) =
      -(X ^ 5 - X) * (atOne (δ j) * ((X ^ 6) ^ j - (-X ^ 12) ^ j)) by
        linear_combination atOne (δ j) * atOne_coefG j, ← Finset.mul_sum] at q
    exact (mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr hb)
  refine ⟨s1, ?_⟩
  have q := congrArg (fun p => X ^ 6 * (1 + X ^ 6) ^ 3 * atOne p) hE
  simp only [map_sum, map_mul, map_zero, mul_zero, Finset.mul_sum] at q
  rw [Finset.sum_congr rfl fun j hj => show
    X ^ 6 * (1 + X ^ 6) ^ 3 * (atOne (δ j) * atOne (residual j)) =
      (1 + X ^ 6) * wMain * Φ * ((j : ℚ[X]) * atOne (γ j)) +
        X ^ 6 * wF * (atOne (δ j) * ((X ^ 6) ^ j - (-1) ^ j)) +
        wG * (atOne (δ j) * ((X ^ 6) ^ j - (-X ^ 12) ^ j)) by
      linear_combination atOne (δ j) * atOne_residual j +
        (1 + X ^ 6) * wMain * (j : ℚ[X]) * hw j hj,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sA, sB, mul_zero, mul_zero, add_zero, add_zero, mul_eq_zero] at q
  exact q.resolve_left (mul_ne_zero (mul_ne_zero hm wMain_ne_zero) hΦ)

end MirrorPair

end ConjectureProofs.AJ
