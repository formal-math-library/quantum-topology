import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Published2.SymmetricHomfly.Recursion

/-!
# Tests for the recursions of the symmetrically coloured HOMFLY-PT invariants

The recursions kill the invariants of the unknot and of the right-handed trefoil in space, they have
the least order, and their values at `q = 1` are the `Q`-deformed A-polynomials.
-/

namespace Published2.SymmetricHomflyTests

open Homfly Polynomial SymmetricHomfly
open scoped LaurentPolynomial

/-- The recursion of the unknot kills its invariants coloured by the symmetric powers. -/
theorem isRecursion_unknotRecursion :
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) symmetricUnknotValue
      (unknotRecursion AQField.a AQField.q) := by
  intro n
  have h : ((AQField.q : AQField) ^ (n + 1)) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 fun h =>
    SymColour.zpow_ne_one_of_independent SymColour.independent_AQField (((n + 1) * 2 : ℕ) : ℤ)
      (by omega) (Units.ext (by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, h, Units.val_one]))
  have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  rw [unknotRecursion, sub_eq_add_neg, ← map_neg, SymColour.sum_smul_linear, symmetricUnknotValue,
    symmetricUnknotValue, Finset.prod_range_succ]
  set p := ∏ i ∈ Finset.range n,
    (((AQField.a * AQField.q ^ i : AQFieldˣ) : AQField) - ↑(AQField.a * AQField.q ^ i)⁻¹) /
      (((AQField.q ^ (i + 1) : AQFieldˣ) : AQField) - ↑(AQField.q ^ (i + 1))⁻¹)
  push_cast
  simp only [eval_neg, eval_mul, eval_sub, eval_C, eval_one, eval_X]
  field_simp
  ring

/-- The recursion of the trefoil is the one that the proofs use. -/
private theorem trefoilRecursion_eq {R : Type*} [CommRing R] (a q : R) :
    trefoilRecursion a q = SymColour.trefoilOp a q := by
  simp only [trefoilRecursion, SymColour.trefoilOp, SymColour.trefoilC₀, SymColour.trefoilC₁,
    SymColour.trefoilC₂, map_mul, map_add, map_sub, map_pow, map_neg, map_one]
  ring

/-- The recursion of the trefoil kills the invariants of the right-handed trefoil coloured by the
symmetric powers. -/
theorem isRecursion_trefoilRecursion {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.rightTrefoil P) :
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) P
      (trefoilRecursion (AQField.a : AQField) AQField.q) := by
  rw [trefoilRecursion_eq, SymColour.eq_trefoilSeq hP]
  exact SymColour.isRecursion_trefoilOp two_ne_zero
    (SymColour.zpow_ne_one_of_independent SymColour.independent_AQField)

set_option maxSynthPendingDepth 4 in
/-- At `q = 1` the recursion of the unknot is the `Q`-deformed A-polynomial of the unknot; in
particular no recursion of the unknot has smaller order. -/
theorem isQDeformedAPolynomial_unknotRecursion (a : ℤ[T;T⁻¹]ˣ)
    (ha : (a : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    IsQDeformedAPolynomial symmetricUnknotValue (unknotRecursion a 1) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := SymColour.isQDeformedAPolynomial_unknot
  have ha' : ((a⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [ha, ← LaurentPolynomial.T_add]; simp)
  refine ⟨-γ, fun r hr => h1 r (dvd_neg.1 hr), fun n => ?_, by simpa using h3, ?_⟩
  · have e := SymColour.opValue_C_mul (q := (AQField.q : AQField) ^ 2) (f := symmetricUnknotValue) n
      (-1) (γ.map (mapRingHom laurentToAQField))
    rw [SymColour.isRecursion_iff.1 h2 n, mul_zero, map_neg, map_one, neg_one_mul,
      ← Polynomial.map_neg] at e
    exact e
  · have h5 : (C (LaurentPolynomial.T (-1)) * C (LaurentPolynomial.T 1 ^ 2) : ℤ[T;T⁻¹][X]) =
        C (LaurentPolynomial.T 1) := by
      rw [← C_mul, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      norm_num
    rw [Polynomial.map_neg, ← h4, unknotRecursion, SymColour.unknotAPoly, ha, ha', ← h5]
    simp only [Units.val_one, one_pow, mul_one, map_mul, map_sub, map_one, one_mul]
    ring

/-- At `q = 1` the recursion of the trefoil is the `Q`-deformed A-polynomial of the right-handed
trefoil; in particular no recursion of this knot has smaller order. -/
theorem isQDeformedAPolynomial_trefoilRecursion {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.rightTrefoil P) :
    IsQDeformedAPolynomial P (trefoilRecursion (LaurentPolynomial.T 1) 1) := by
  rw [trefoilRecursion_eq, SymColour.eq_trefoilSeq hP]
  exact SymColour.isQDeformedAPolynomial_trefoilSeq

/-- At `a = q = 1` there is a factor that depends on `x` only; without it the recursions are the
classical A-polynomials `y - 1` and `(y - 1) (x³ y + 1)`, where `x` is the square of the eigenvalue
of the meridian. -/
theorem recursion_one_one {R : Type*} [CommRing R] :
    unknotRecursion (1 : Rˣ) 1 = C (1 - X) * (X - 1) ∧
      trefoilRecursion (1 : R) 1 = C ((1 - X) * (X ^ 2 - 1)) * ((X - 1) * (C (X ^ 3) * X + 1)) := by
  constructor
  · simp [unknotRecursion]
    ring
  · simp [trefoilRecursion]
    ring

/-- For `a = q`, the case of the one-dimensional representation of `gl_1`, all invariants of framing
zero are `1`, and the recursions kill the constant sequence. -/
theorem eval_one_recursion {R : Type*} [CommRing R] (q : Rˣ) :
    (unknotRecursion q q).eval 1 = 0 ∧ (trefoilRecursion (q : R) q).eval 1 = 0 := by
  constructor
  · simp [unknotRecursion]
  · simp [trefoilRecursion]
    ring

end Published2.SymmetricHomflyTests
