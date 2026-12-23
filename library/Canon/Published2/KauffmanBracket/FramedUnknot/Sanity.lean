/-
Tests for the value of a coloured unknot with a framing.
-/
import Canon.Published2.KauffmanBracket.FramedUnknot
import Canon.Published2.KauffmanBracket.UnknotValue.Sanity
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.QuantumRep.Colour

/-!
# Tests for the value of a coloured unknot with a framing

The values for the framings `1` and `-1` are those of the library's Kauffman multi-bracket on the
diagrams of the unknot with one crossing, for all colours.  For the framing `1` they are quantum
integers times powers of the parameter, without a sign.
-/

namespace Published2.KauffmanBracket.FramedUnknotSanity

open Polynomial LaurentPolynomial LinkPoly

variable {R : Type*} [CommRing R]

/-- The value of the round circle with the colour `S_k` over the Laurent polynomials. -/
private theorem colouredUnknotValue_T (k : ℕ) :
    colouredUnknotValue (isUnit_T (R := ℤ) 1).unit k =
      (-1) ^ k * ∑ j ∈ Finset.range (k + 1), T (2 * (k : ℤ) - 4 * (j : ℤ)) := by
  rw [← eval_chebyshevS_loopValue, colouredUnknotValue, unknotValue]
  congr 1
  rw [inv_unit_T]
  simp [StateSum.loopValue, T_pow]

/-- The Kauffman multi-bracket of the circle with one positive curl, coloured by `S_k`, is the value
of the unknot with framing `1`. -/
theorem multiBracket_kink (k : ℕ) :
    multiBracket (Diagram.Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (k : ℤ)) =
      framedUnknotValue (isUnit_T 1).unit 1 k := by
  rw [multiBracket_kinkCode_chebyshevS_eq, framedUnknotValue, colouredUnknotValue_T,
    val_neg_one_pow_mul_unit_T_pow_zpow]
  simp

/-- The Kauffman multi-bracket of the circle with one negative curl, coloured by `S_k`, is the value
of the unknot with framing `-1`. -/
theorem multiBracket_kink_neg (k : ℕ) :
    multiBracket (Diagram.Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (k : ℤ)) =
      framedUnknotValue (isUnit_T 1).unit (-1) k := by
  rw [multiBracket_kinkCode_chebyshevS_eq, framedUnknotValue, colouredUnknotValue_T,
    val_neg_one_pow_mul_unit_T_pow_zpow]
  simp

/-- With the framing `0` it is the value of the round circle. -/
theorem framedUnknotValue_zero (A : Rˣ) (k : ℕ) :
    framedUnknotValue A 0 k = colouredUnknotValue A k := by
  simp [framedUnknotValue]

/-- With the framing `1` it is `A ^ (k ^ 2 + 2 * k)` times the quantum integer `[k + 1]` in
`A ^ 2`. -/
theorem framedUnknotValue_one (A : Rˣ) (k : ℕ) :
    framedUnknotValue A 1 k =
      (A : R) ^ (k ^ 2 + 2 * k) * QuantumGroup.qInt (A ^ 2) ((k : ℤ) + 1) := by
  rw [framedUnknotValue, UnknotValueSanity.colouredUnknotValue_eq_qInt]
  have h : ((-1 : R) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [zpow_one]
  push_cast
  linear_combination (A : R) ^ (k ^ 2 + 2 * k) * QuantumGroup.qInt (A ^ 2) ((k : ℤ) + 1) * h

/-- In a field the factor of a twist is the library's twist of the colour `k`. -/
theorem framedUnknotValue_add_one {K : Type*} [Field K] (A : Kˣ) (f : ℤ) (k : ℕ) :
    framedUnknotValue A (f + 1) k = QuantumRep.twistValue (A : K) k * framedUnknotValue A f k := by
  rw [framedUnknotValue, framedUnknotValue, zpow_add_one, QuantumRep.twistValue]
  push_cast
  ring_nf

/-- The unknot of colour `1` with the framing `1` has the value `A ^ 5 + A`. -/
theorem framedUnknotValue_one_one (A : Rˣ) :
    framedUnknotValue A 1 1 = (A : R) ^ 5 + (A : R) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h1 := (UnknotValueSanity.colouredUnknotValue_small A).2.1
  rw [framedUnknotValue, Nat.cast_one, h1]
  simp
  linear_combination ((A : R) * ((A : R) * ((A⁻¹ : Rˣ) : R)) + (A : R)) * h

/-- The unknot of colour `2` with the framing `1` has the value `A ^ 12 + A ^ 8 + A ^ 4`. This is
the bracket `A ^ 12 + A ^ 8 + A ^ 4 + 1` of two parallel circles linked once, each with the framing
`1`, less that of the empty link. -/
theorem framedUnknotValue_one_two (A : Rˣ) :
    framedUnknotValue A 1 2 = (A : R) ^ 12 + (A : R) ^ 8 + (A : R) ^ 4 := by
  have h : (A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  have h2 := (UnknotValueSanity.colouredUnknotValue_small A).2.2
  rw [framedUnknotValue, Nat.cast_ofNat, h2]
  simp
  linear_combination (A : R) ^ 4 * h

end Published2.KauffmanBracket.FramedUnknotSanity
