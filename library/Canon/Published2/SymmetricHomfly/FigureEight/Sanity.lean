import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightValue
import Canon.Lemmas.Homfly.SymmetricColoured.Reduced
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Lemmas.Links2.SymmetricHomfly.FigureEight
import Canon.Published2.SymmetricHomfly.FigureEight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests of the coloured HOMFLY-PT polynomials of the figure-eight knot

* The polynomials are the reduced invariants of the figure-eight knot in space. They are `1` for the
  trivial colour and for `a = q`; the first one is the HOMFLY-PT polynomial of the knot, and for
  `a = q²` they are the coloured Jones polynomials.
* The mirror curve comes from the `Q`-deformed A-polynomial of these invariants, and at `Q = 1` it
  contains the A-polynomial.
-/

namespace Published2.SymmetricHomflySanity.FigureEight

open Polynomial SymmetricHomfly

variable {R : Type*} [CommRing R]

/-! ### Gaussian binomial coefficients -/

section Binomial

variable (Q : Rˣ)

theorem qBinomialNat_zero_right (n : ℕ) : qBinomialNat Q n 0 = 1 := by
  cases n <;> rfl

/-- The step from one row of Gaussian binomial coefficients to the next, if the ratios in the row
are known. -/
theorem qBinomialNat_succ_left_of {n : ℕ} (h : ∀ k, (Q : R) ^ k * (1 - (Q : R) ^ (k + 1)) *
    qBinomialNat Q n (k + 1) = ((Q : R) ^ k - (Q : R) ^ n) * qBinomialNat Q n k) (k : ℕ) :
    ((Q : R) ^ k - (Q : R) ^ (n + 1)) * qBinomialNat Q (n + 1) k =
      (Q : R) ^ k * (1 - (Q : R) ^ (n + 1)) * qBinomialNat Q n k := by
  cases k with
  | zero => simp [qBinomialNat_zero_right]
  | succ k =>
    rw [qBinomialNat, Units.val_pow_eq_pow_val]
    linear_combination (-(Q : R)) * h k

theorem qBinomialNat_succ_right (n k : ℕ) : (Q : R) ^ k * (1 - (Q : R) ^ (k + 1)) *
    qBinomialNat Q n (k + 1) = ((Q : R) ^ k - (Q : R) ^ n) * qBinomialNat Q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinomialNat]
  | succ n ih =>
    rw [qBinomialNat_succ_left_of Q ih, qBinomialNat, Units.val_pow_eq_pow_val]
    linear_combination (Q : R) ^ (k + 1) * ih k

end Binomial

/-! ### The terms of the sum -/

section Term

variable (a q : Rˣ)

/-- A term of the sum for the coloured polynomial. -/
def term (r k : ℕ) : R :=
  qBinomial (q ^ 2) r k * ((a ^ (2 * k) * q ^ (2 * (k ^ 2 - k)) : Rˣ) : R) *
    Ring.qPochhammer ((a ^ (-2 : ℤ) * q ^ 2 : Rˣ) : R) ((q ^ (-2 : ℤ) : Rˣ) : R) k *
    Ring.qPochhammer ((a ^ (-2 : ℤ) * q ^ (-2 * r : ℤ) : Rˣ) : R) ((q ^ (-2 : ℤ) : Rˣ) : R) k

theorem figureEightValue_eq_sum (r : ℕ) :
    figureEightValue a q r = ∑ k ∈ Finset.range (r + 1), term a q r k :=
  rfl

theorem qPochhammer_succ (x p : R) (k : ℕ) :
    Ring.qPochhammer x p (k + 1) = Ring.qPochhammer x p k * (1 - x * p ^ k) :=
  Finset.prod_range_succ _ _

end Term

/-! ### The knot -/

section Knot

open Homfly Homfly.SymColour

/-- The polynomials are the reduced invariants of the figure-eight knot in space. -/
theorem isReducedSymmetricColouredHomfly_iff {P : ℕ → AQField} :
    IsReducedSymmetricColouredHomfly Knot.figureEight P ↔
      P = figureEightValue AQField.a AQField.q := by
  have key (r : ℕ) : figureEightSeq AQField.a AQField.q r =
      figureEightValue AQField.a AQField.q r * symmetricUnknotValue r := by
    rw [Links.SymmetricHomfly.figureEightSeq_eq _
      (zpow_ne_one_of_independent independent_AQField), symmetricUnknotValue_eq, mul_comm]
  obtain ⟨f, hf, -⟩ := existsUnique_isSymmetricColouredHomfly_figureEight
  constructor
  · intro h
    funext r
    exact mul_right_cancel₀ (symmetricUnknotValue_ne_zero r)
      ((congrFun (eq_figureEightSeq h) r).trans (key r))
  · rintro rfl
    rw [IsReducedSymmetricColouredHomfly, ← funext key, ← eq_figureEightSeq hf]
    exact hf

end Knot

/-! ### The mirror curve -/

section Curve

open Homfly
open scoped LaurentPolynomial

/-- The operator of order three that kills the unreduced invariants is at `q = 1` the mirror curve
with `Q = a²`, up to the factor `-a² (1 - a² x²)²` and the substitution `y = a α`. -/
theorem figureEightOp_one_comp (a : R) :
    (SymColour.figureEightOp a 1).comp (C (C a) * X) =
      C (-C (a ^ 2) * (1 - C (a ^ 2) * X ^ 2) ^ 2) * figureEightCurve (a ^ 2) := by
  simp only [SymColour.figureEightOp_one, SymColour.figureEightCubicAt, add_comp, mul_comp, C_comp,
    pow_comp, X_comp, figureEightCurve]
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat]
  ring

set_option maxSynthPendingDepth 4 in
/-- In this way the mirror curve comes from the `Q`-deformed A-polynomial of the invariants of the
figure-eight knot in space. -/
theorem exists_isQDeformedAPolynomial {f : ℕ → AQField}
    (hf : IsSymmetricColouredHomfly Knot.figureEight f) {a : ℤ[T;T⁻¹]}
    (ha : a = LaurentPolynomial.T 1) : ∃ A, IsQDeformedAPolynomial f A ∧
      A.comp (C (C a) * X) =
        C (-C (a ^ 2) * (1 - C (a ^ 2) * X ^ 2) ^ 2) * figureEightCurve (a ^ 2) := by
  subst ha
  refine ⟨SymColour.figureEightA, SymColour.eq_figureEightSeq hf ▸
    SymColour.isQDeformedAPolynomial_figureEightSeq, ?_⟩
  rw [← figureEightOp_one_comp, SymColour.figureEightOp_one, SymColour.figureEightA,
    SymColour.figureEightCubic]

/-- At `Q = 1` the mirror curve has the factors `α - 1`, `β - 1` and the A-polynomial of the
figure-eight knot. -/
theorem figureEightCurve_one : figureEightCurve (1 : R) =
    (1 - X) * (C X - 1) * (X - X * C X - C X ^ 2 - 2 * X * C X ^ 2 - X ^ 2 * C X ^ 2 - X * C X ^ 3 +
      X * C X ^ 4) := by
  simp only [figureEightCurve, map_mul, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat,
    one_pow, mul_one]
  ring

end Curve

/-! ### Values -/

section Value

variable (a q : Rˣ)

theorem figureEightValue_zero : figureEightValue a q 0 = 1 := by
  simp [figureEightValue, qBinomial, qBinomialNat, Ring.qPochhammer]

/-- The reduced HOMFLY-PT polynomial of the figure-eight knot. -/
theorem figureEightValue_one : figureEightValue a q 1 =
    (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2 + 1 - (q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2 := by
  simp only [figureEightValue, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial,
    qBinomialNat, Ring.qPochhammer, Finset.prod_range_succ, Finset.prod_range_zero]
  simp
  linear_combination (((a⁻¹ : Rˣ) : R) ^ 2 * (q : R) ^ 2 * ((q⁻¹ : Rˣ) : R) ^ 2 - (q : R) ^ 2 -
    ((q⁻¹ : Rˣ) : R) ^ 2) * ((a : R) * ((a⁻¹ : Rˣ) : R) + 1) * a.mul_inv +
    ((a⁻¹ : Rˣ) : R) ^ 2 * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1) * q.mul_inv

/-- For `a = q` all coloured polynomials are `1`. -/
theorem figureEightValue_self (r : ℕ) : figureEightValue q q r = 1 := by
  have h : ∀ k ∈ Finset.range r, term q q r (k + 1) = 0 := fun k _ => by
    have h1 : Ring.qPochhammer ((q ^ (-2 : ℤ) * q ^ 2 : Rˣ) : R) ((q ^ (-2 : ℤ) : Rˣ) : R)
        (k + 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.2 k.succ_pos) ?_
      rw [← zpow_natCast, ← zpow_add]
      simp
    rw [term, h1, mul_zero, zero_mul]
  rw [figureEightValue_eq_sum, Finset.sum_range_succ', Finset.sum_eq_zero h, term,
    show qBinomial (q ^ 2) r 0 = qBinomialNat (q ^ 2) r 0 from rfl, qBinomialNat_zero_right]
  simp [Ring.qPochhammer]

theorem term_sq_aux {F : Type*} [Field F] {z p s B B' : F} (hz : z ≠ 0) (hp : p ≠ 0) (hs : s ≠ 0)
    (h : p ^ 2 * (1 - z ^ 2 * p ^ 2) * B' = (p ^ 2 - s ^ 2) * B) (M P S : F) :
    B' * (M * (z ^ 4 * p ^ 4)) * (P * (1 - (z ^ 2 * p ^ 2)⁻¹)) *
        (S * (1 - (z ^ 4 * s ^ 2 * p ^ 2)⁻¹)) =
      B * M * P * S * ((s * p * z ^ 2 - (s * p * z ^ 2)⁻¹) * (s * p⁻¹ - p * s⁻¹)) := by
  have h1 : B' * (M * (z ^ 4 * p ^ 4)) * (P * (1 - (z ^ 2 * p ^ 2)⁻¹)) *
      (S * (1 - (z ^ 4 * s ^ 2 * p ^ 2)⁻¹)) = -(p ^ 2 * (1 - z ^ 2 * p ^ 2) * B') *
        (M * P * S * (s ^ 2 * p ^ 2 * z ^ 4 - 1) / (s ^ 2 * p ^ 2 * z ^ 2)) := by
    field_simp
    ring
  rw [h1, h]
  field_simp
  ring

/-- For `a = q²` the coloured polynomials are the coloured Jones polynomials of the figure-eight
knot, in Habiro's form. -/
theorem figureEightValue_sq {F : Type*} [Field F] (q : Fˣ) (r : ℕ) : figureEightValue (q ^ 2) q r =
    ∑ k ∈ Finset.range (r + 1), ∏ j ∈ Finset.range k,
      (((q ^ (r + j + 2 : ℤ) : Fˣ) : F) - ((q ^ (-(r + j + 2) : ℤ) : Fˣ) : F)) *
        (((q ^ (r - j : ℤ) : Fˣ) : F) - ((q ^ (j - r : ℤ) : Fˣ) : F)) := by
  have hq := q.ne_zero
  have h : ∀ k, term (q ^ 2) q r k = ∏ j ∈ Finset.range k,
      (((q ^ (r + j + 2 : ℤ) : Fˣ) : F) - ((q ^ (-(r + j + 2) : ℤ) : Fˣ) : F)) *
        (((q ^ (r - j : ℤ) : Fˣ) : F) - ((q ^ (j - r : ℤ) : Fˣ) : F)) := fun k => by
    induction k with
    | zero => simp [term, qBinomial, qBinomialNat_zero_right, Ring.qPochhammer]
    | succ k ih =>
      have hB := qBinomialNat_succ_right (q ^ 2) r k
      rw [pow_succ' _ k, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm 2 k, mul_comm 2 r,
        pow_mul, pow_mul] at hB
      have hM : (((q ^ 2) ^ (2 * (k + 1)) * q ^ (2 * ((k + 1) ^ 2 - (k + 1))) : Fˣ) : F) =
          (((q ^ 2) ^ (2 * k) * q ^ (2 * (k ^ 2 - k)) : Fˣ) : F) *
            ((q : F) ^ 4 * ((q : F) ^ k) ^ 4) := by
        have h : 2 * ((k + 1) ^ 2 - (k + 1)) = 2 * (k ^ 2 - k) + 4 * k := by
          have h1 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
          have h2 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
          omega
        rw [h]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        ring
      have hP : ((((q ^ 2) ^ (-2 : ℤ) * q ^ 2 : Fˣ) : F) * ((q ^ (-2 : ℤ) : Fˣ) : F) ^ k) =
          ((q : F) ^ 2 * ((q : F) ^ k) ^ 2)⁻¹ := by
        have h : (q ^ 2) ^ (-2 : ℤ) * q ^ 2 * (q ^ (-2 : ℤ)) ^ k = (q ^ 2 * (q ^ k) ^ 2)⁻¹ := by
          group
        simpa using congrArg Units.val h
      have hS : (((q ^ 2) ^ (-2 : ℤ) * q ^ (-2 * r : ℤ) : Fˣ) : F) *
          ((q ^ (-2 : ℤ) : Fˣ) : F) ^ k =
          ((q : F) ^ 4 * ((q : F) ^ r) ^ 2 * ((q : F) ^ k) ^ 2)⁻¹ := by
        have h : (q ^ 2) ^ (-2 : ℤ) * q ^ (-2 * r : ℤ) * (q ^ (-2 : ℤ)) ^ k =
            (q ^ 4 * (q ^ r) ^ 2 * (q ^ k) ^ 2)⁻¹ := by
          group
        simpa using congrArg Units.val h
      have h1 : ((q ^ (r + k + 2 : ℤ) : Fˣ) : F) = (q : F) ^ r * (q : F) ^ k * (q : F) ^ 2 := by
        rw [zpow_add, zpow_add]
        rfl
      have h1' : ((q ^ (-(r + k + 2) : ℤ) : Fˣ) : F) =
          ((q : F) ^ r * (q : F) ^ k * (q : F) ^ 2)⁻¹ := by
        rw [zpow_neg, Units.val_inv_eq_inv_val, h1]
      have h2 : ((q ^ (r - k : ℤ) : Fˣ) : F) = (q : F) ^ r * ((q : F) ^ k)⁻¹ := by
        rw [zpow_sub]
        simp
      have h3 : ((q ^ (k - r : ℤ) : Fˣ) : F) = (q : F) ^ k * ((q : F) ^ r)⁻¹ := by
        rw [zpow_sub]
        simp
      rw [Finset.prod_range_succ, ← ih, term, term, qPochhammer_succ, qPochhammer_succ, hM, hP, hS,
        h1, h1', h2, h3]
      exact term_sq_aux hq (pow_ne_zero k hq) (pow_ne_zero r hq) hB _ _ _
  exact Finset.sum_congr rfl fun k _ => h k

end Value

end Published2.SymmetricHomflySanity.FigureEight
