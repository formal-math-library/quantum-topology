/-
Tests of the eigenvalues of a circle around parallel strands in the Kauffman bracket.
-/
import Canon.Published2.KauffmanBracket.Encircling
import Canon.TemperleyLieb.Encircle.Sanity

/-!
# Tests of the eigenvalues of the encircling circle

Around no strand the circle is a loop, and around one strand its value is that of the Hopf link
over the unknot.  The circle acts on a Jones–Wenzl idempotent by this scalar, and on any tangle by
it modulo the diagrams with fewer through strands.
-/

namespace Published2.KauffmanBracket.EncirclingTests

open TemperleyLiebB TL

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Around no strand the circle is a free loop, whose value is `-A² - A⁻²`. -/
theorem encirclingValue_zero : encirclingValue A 0 = bracketLoop A := by
  unfold encirclingValue bracketLoop
  ring

/-- Around one strand the value is `-A⁴ - A⁻⁴`. -/
theorem encirclingValue_one :
    encirclingValue A 1 = -(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4 := by
  unfold encirclingValue
  ring

/-- The unit `2` of the integers modulo `101`. -/
def two : (ZMod 101)ˣ :=
  ⟨2, 51, by decide, by decide⟩

/-- Modulo `101` at `A = 2` a circle around one strand has the value `-(16 + 1/16) = 66`. -/
theorem encirclingValue_two_one : encirclingValue two 1 = 66 := by
  decide

/-- Modulo `101` at `A = 2` a circle around two strands has the value `-(64 + 1/64) = 7`. -/
theorem encirclingValue_two_two : encirclingValue two 2 = 7 := by
  decide

/-- The value is the coefficient of the identity diagram in the encircled strands. -/
theorem encirclingValue_eq_eps (k : ℕ) :
    encirclingValue A k = eps R (bracketLoop A) k (encircle A k 1) := by
  rw [EncircleSanity.eps_encircle_one]
  unfold encirclingValue
  ring

/-- A Jones–Wenzl idempotent on `k` strands is an eigenvector of the encircling operator, with the
value as eigenvalue. -/
theorem encircle_of_isJonesWenzlIdempotent {k : ℕ} {f : TL R (bracketLoop A) k}
    (hf : IsJonesWenzlIdempotent f) : encircle A k f = encirclingValue A k • f := by
  rw [EncircleSanity.encircle_of_isJonesWenzlIdempotent A hf]
  congr 1
  unfold encirclingValue
  ring

/-- A circle around `k` parallel strands is the value times the strands, modulo the diagrams with
fewer through strands. -/
theorem encircle_one_sub_mem_span (k : ℕ) :
    encircle A k 1 - encirclingValue A k • (1 : TL R (bracketLoop A) k) ∈
      TwoSidedIdeal.span
        {y : TL R (bracketLoop A) k | ∃ i hi, y = gen R (bracketLoop A) i hi} := by
  have h := EncircleSanity.encircle_one_sub_mem_span A k
  have e : encirclingValue A k =
      -(A : R) ^ (2 * k + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * k + 2) := by
    unfold encirclingValue
    ring
  rwa [e]

/-- The values satisfy the recursion of the Chebyshev polynomials in `A² + A⁻²`. -/
theorem encirclingValue_add_two (k : ℕ) :
    encirclingValue A (k + 2) =
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * encirclingValue A (k + 1) - encirclingValue A k := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  unfold encirclingValue
  linear_combination ((A : R) ^ (2 * k + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * k + 2)) *
    ((A : R) * ((A⁻¹ : Rˣ) : R) + 1) * h

/-- The mirror image of the circle has the same value. -/
theorem encirclingValue_inv (k : ℕ) : encirclingValue A⁻¹ k = encirclingValue A k := by
  unfold encirclingValue
  rw [inv_inv, add_comm]

/-- At `A = -1`, where crossings are not seen, the circle is a free loop of value `-2`. -/
theorem encirclingValue_neg_one (k : ℕ) : encirclingValue (-1 : Rˣ) k = -2 := by
  unfold encirclingValue
  have h : ((-1 : Rˣ)⁻¹) = -1 := by simp
  rw [h, Units.val_neg, Units.val_one, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, neg_one_sq,
    one_pow]
  norm_num

end Published2.KauffmanBracket.EncirclingTests
