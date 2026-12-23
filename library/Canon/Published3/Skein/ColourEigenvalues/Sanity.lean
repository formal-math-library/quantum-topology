/-
Tests of the scalars by which a twist and a small circle act on a coloured strand.
-/
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Skein.Chebyshev
import Canon.Published3.Skein.ColourEigenvalues
import Canon.QuantumRep.Colour
import Canon.Skein.TwicePuncturedDisc.Lambda
import Canon.TemperleyLieb.Encircle.Sanity
import Canon.WRT.Bracket

/-!
# Tests of the eigenvalues of the Kauffman bracket colours

* The twist eigenvalues are `1`, `-A³` and `A⁸` for the first three colours.  A positive curl added
  to a planar knot diagram multiplies its bracket coloured by the `n`-th Chebyshev polynomial by
  `μ_n`, and a negative curl divides it by `μ_n`.  Different colours have different twist
  eigenvalues when `A` is a variable.
* The circle eigenvalue `λ_0` is the value of a circle.  Every Jones–Wenzl idempotent on `n` strands
  is an eigenvector of the encircling operator of the Temperley–Lieb algebra, for the eigenvalue
  `λ_n`.
-/

namespace Published3.SkeinSanity

open Published3.Skein Diagram LinkPoly LaurentPolynomial Polynomial TemperleyLiebB

variable {R : Type*} [CommRing R]

section Twist

/-- The colour `0` has no twist eigenvalue to pay. -/
theorem twistEigenvalue_zero (A : R) : twistEigenvalue A 0 = 1 := by
  simp [twistEigenvalue]

/-- The colour `1` is a plain strand: a positive curl of it is `-A³` times the strand. -/
theorem twistEigenvalue_one (A : R) : twistEigenvalue A 1 = -A ^ 3 := by
  simp [twistEigenvalue]

/-- A full twist of two strands that carry the Jones–Wenzl idempotent is `A⁸`. -/
theorem twistEigenvalue_two (A : R) : twistEigenvalue A 2 = A ^ 8 := by
  simp [twistEigenvalue]

/-- The twist eigenvalue of the next colour. -/
theorem twistEigenvalue_succ (A : R) (n : ℕ) :
    twistEigenvalue A (n + 1) = -A ^ (2 * n + 3) * twistEigenvalue A n := by
  rw [twistEigenvalue, twistEigenvalue]
  ring

/-- The twist eigenvalue is the factor of a full twist in the surgery formula. -/
theorem twistEigenvalue_eq_twistFactor (A : Rˣ) (n : ℕ) :
    twistEigenvalue (A : R) n = WRT.twistFactor A n := by
  rw [twistEigenvalue, WRT.twistFactor]
  push_cast
  ring

/-- In a field the twist eigenvalues are the twists of the quantum representations. -/
theorem twistEigenvalue_eq_twistValue {K : Type*} [Field K] (A : K) (n : ℕ) :
    twistEigenvalue A n = QuantumRep.twistValue A n := by
  rw [twistEigenvalue, QuantumRep.twistValue]
  congr 2
  ring

/-- A left-handed twist undoes a right-handed one. -/
theorem twistEigenvalue_mul_twistEigenvalue_inv (A : Rˣ) (n : ℕ) :
    twistEigenvalue (A : R) n * twistEigenvalue ((A⁻¹ : Rˣ) : R) n = 1 := by
  rw [twistEigenvalue, twistEigenvalue, mul_mul_mul_comm, ← mul_pow, ← mul_pow, Units.mul_inv]
  simp

/-- A positive curl added to a planar knot diagram multiplies the Kauffman bracket of the diagram
coloured by the `n`-th Chebyshev polynomial by the twist eigenvalue of the colour `n`. -/
theorem multiBracketAt_addsCurl (A : Rˣ) {D D' : PD} (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (h : PD.AddsCurl true D D') (n : ℕ) :
    multiBracketAt A D' (fun _ => Chebyshev.S R n) =
      twistEigenvalue (A : R) n * multiBracketAt A D fun _ => Chebyshev.S R n := by
  rw [multiBracketAt_chebyshevS_of_addsCurl A hD h1 h n (multiBracket_kinkCode_mul_kinkCode n),
    twistEigenvalue_eq_twistFactor, WRT.twistFactor, if_pos rfl, zpow_one]

/-- A negative curl added to the diagram divides the bracket by the twist eigenvalue. -/
theorem twistEigenvalue_mul_multiBracketAt_addsCurl (A : Rˣ) {D D' : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (h : PD.AddsCurl false D D') (n : ℕ) :
    twistEigenvalue (A : R) n * multiBracketAt A D' (fun _ => Chebyshev.S R n) =
      multiBracketAt A D fun _ => Chebyshev.S R n := by
  rw [multiBracketAt_chebyshevS_of_addsCurl A hD h1 h n (multiBracket_kinkCode_mul_kinkCode n),
    twistEigenvalue_eq_twistFactor, WRT.twistFactor, if_neg Bool.false_ne_true, zpow_neg_one,
    ← mul_assoc, Units.mul_inv, one_mul]

/-- At a root of unity `A` with `A ^ (4 r) = 1`, adding `r` twists does not change a strand of even
colour. -/
theorem twistEigenvalue_two_mul_pow {A : R} {r : ℕ} (hA : A ^ (4 * r) = 1) (n : ℕ) :
    twistEigenvalue A (2 * n) ^ r = 1 := by
  have h : ((2 * n) ^ 2 + 2 * (2 * n)) * r = 4 * r * (n ^ 2 + n) := by ring
  rw [twistEigenvalue, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul, h, pow_mul, hA, one_pow]

/-- For the variable `A` of the Laurent polynomials, different colours have different twist
eigenvalues. -/
theorem twistEigenvalue_injective : Function.Injective (twistEigenvalue (T 1 : ℤ[T;T⁻¹])) := by
  have h : ∀ n : ℕ, twistEigenvalue (T 1 : ℤ[T;T⁻¹]) n =
      LaurentPolynomial.C ((-1) ^ n) * T ((n ^ 2 + 2 * n : ℕ) : ℤ) := fun n => by
    rw [twistEigenvalue, T_pow, mul_one, map_pow, map_neg, map_one]
  intro m n hmn
  rw [h, h] at hmn
  have hdeg := congrArg LaurentPolynomial.degree hmn
  rw [degree_C_mul_T _ _ (pow_ne_zero _ (by norm_num)),
    degree_C_mul_T _ _ (pow_ne_zero _ (by norm_num)), WithBot.coe_inj, Nat.cast_inj] at hdeg
  exact Nat.succ_injective (Nat.pow_left_injective two_ne_zero
    (show (m + 1) ^ 2 = (n + 1) ^ 2 by linarith))

end Twist

section Circle

/-- The circle eigenvalue of a natural number, written with natural powers of `A` and `A⁻¹`. -/
theorem circleEigenvalue_natCast (A : Rˣ) (n : ℕ) :
    circleEigenvalue A n = -(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2) := by
  have h : -2 * (n : ℤ) - 2 = -((2 * n + 2 : ℕ) : ℤ) := by push_cast; ring
  have h' : 2 * (n : ℤ) + 2 = ((2 * n + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [circleEigenvalue, h, h', zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  ring

/-- In a field the circle eigenvalues of the colours are the scalars of the quantum representations
for curves around a coloured point. -/
theorem circleEigenvalue_eq_peripheralValue {K : Type*} [Field K] (A : Kˣ) (n : ℕ) :
    circleEigenvalue A n = QuantumRep.peripheralValue (A : K) n := by
  rw [circleEigenvalue_natCast, QuantumRep.peripheralValue, Units.val_inv_eq_inv_val]
  ring

/-- The circle eigenvalue of the colour `0` is the value of a circle in the Kauffman bracket. -/
theorem circleEigenvalue_zero (A : Rˣ) : circleEigenvalue A 0 = bracketLoop A :=
  circleEigenvalue_natCast A 0

/-- The circle eigenvalue of the colour `1`: the Hopf link is this multiple of the unknot. -/
theorem circleEigenvalue_one (A : Rˣ) :
    circleEigenvalue A 1 = -(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4 :=
  circleEigenvalue_natCast A 1

/-- Every Jones–Wenzl idempotent on `n` strands with a circle around it is the idempotent times the
circle eigenvalue of the colour `n`. -/
theorem encircle_eq_circleEigenvalue_smul (A : Rˣ) {n : ℕ} {f : TL R (bracketLoop A) n}
    (hf : IsJonesWenzlIdempotent f) : encircle A n f = circleEigenvalue A n • f := by
  rw [circleEigenvalue_natCast, EncircleSanity.encircle_of_isJonesWenzlIdempotent A hf]

/-- At a complex number the circle eigenvalues are the numbers `λ_k` of the twice-punctured disc. -/
theorem circleEigenvalue_eq_lambda (A : ℂˣ) (k : ℤ) :
    circleEigenvalue A k = Skein.TwicePuncturedDisc.lambda A k := by
  rw [circleEigenvalue, Skein.TwicePuncturedDisc.lambda, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val]

/-- The circle eigenvalue of the colour `n` is minus the Chebyshev polynomial `T_(n+1)` with
`T_m (u + u⁻¹) = u ^ m + u ^ (-m)`, at `A ^ 2 + A ^ (-2)`. -/
theorem circleEigenvalue_eq_chebyshev (A : Rˣ) (n : ℤ) :
    circleEigenvalue A n =
      -(Chebyshev.C R (n + 1)).eval (((A ^ 2 : Rˣ) : R) + (((A ^ 2)⁻¹ : Rˣ) : R)) := by
  have h := Polynomial.Chebyshev.aeval_C_unit_add_inv (R := R) (B := R) (A ^ 2) (n + 1)
  rw [Polynomial.coe_aeval_eq_eval] at h
  rw [h, circleEigenvalue, ← zpow_natCast A 2, ← zpow_mul, ← zpow_mul]
  congr 5 <;> push_cast <;> ring

/-- The difference of two circle eigenvalues, a product: two colours `m`, `n` can be told apart by a
circle unless `A ^ (2 * (m - n))` or `A ^ (2 * (m + n + 2))` is `1`. -/
theorem circleEigenvalue_sub (A : Rˣ) (m n : ℤ) :
    circleEigenvalue A n - circleEigenvalue A m =
      ((A ^ (-2 * m - 2) : Rˣ) : R) * (((A ^ (2 * (m - n)) : Rˣ) : R) - 1) *
        (((A ^ (2 * (m + n + 2)) : Rˣ) : R) - 1) := by
  have h1 : A ^ (2 * m + 2) = A ^ (-2 * m - 2) * A ^ (2 * (m - n)) * A ^ (2 * (m + n + 2)) := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    ring
  have h2 : A ^ (-2 * n - 2) = A ^ (-2 * m - 2) * A ^ (2 * (m - n)) := by
    rw [← zpow_add]
    congr 1
    ring
  have h3 : A ^ (2 * n + 2) = A ^ (-2 * m - 2) * A ^ (2 * (m + n + 2)) := by
    rw [← zpow_add]
    congr 1
    ring
  rw [circleEigenvalue, circleEigenvalue, h1, h2, h3]
  push_cast
  ring

end Circle

end Published3.SkeinSanity
