import Canon.Manifold3.Brieskorn
import Canon.Published3.Manifold3.BrieskornWeight
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests for the weights of a Brieskorn polynomial

The polynomial is weighted homogeneous for these weights.  For pairwise coprime exponents they are
the smallest ones: all others are multiples of them.  For three variables the circle acts with these
weights on the Brieskorn manifold.  For the exponents `2`, `3`, `5` the weights are `15`, `10`, `6`.
-/

namespace Published3.BrieskornWeightSanity

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a variable times its exponent is the product of all exponents. -/
theorem mul_brieskornWeight (p : ι → ℕ) (i : ι) : p i * brieskornWeight p i = ∏ j, p j :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

/-- The Brieskorn polynomial is weighted homogeneous. -/
theorem isWeightedHomogeneous_brieskorn (R : Type*) [CommSemiring R] (p : ι → ℕ) :
    IsWeightedHomogeneous (brieskornWeight p) (∑ i, X i ^ p i : MvPolynomial ι R) (∏ j, p j) :=
  IsWeightedHomogeneous.sum _ _ _ fun i _ => by
    rw [← mul_brieskornWeight p i, ← smul_eq_mul]
    exact (isWeightedHomogeneous_X R _ i).pow _

/-- For pairwise coprime exponents all weights for which the polynomial is weighted homogeneous are
multiples of these. -/
theorem exists_eq_mul_brieskornWeight {p w : ι → ℕ} {d : ℕ} (hp : ∀ i, p i ≠ 0)
    (hc : Pairwise fun i j => (p i).Coprime (p j)) (hw : ∀ i, p i * w i = d) :
    ∃ c, ∀ i, w i = c * brieskornWeight p i := by
  obtain ⟨c, rfl⟩ : ∏ j, p j ∣ d := Fintype.prod_dvd_of_isRelPrime
    (fun i j h => Nat.coprime_iff_isRelPrime.1 (hc h)) fun i => ⟨w i, (hw i).symm⟩
  refine ⟨c, fun i => mul_left_cancel₀ (hp i) ?_⟩
  rw [hw, ← mul_brieskornWeight p i]
  ring

/-- The exponents `2`, `3`, `5` of the Poincaré sphere: the weights are `15`, `10`, `6`. -/
theorem brieskornWeight_two_three_five : brieskornWeight ![2, 3, 5] = ![15, 10, 6] := by
  decide

/-- The circle acts on the Brieskorn manifold of three exponents with these weights. -/
theorem smul_mem_brieskornLink {p : Fin 3 → ℕ} {z : EuclideanSpace ℂ (Fin 3)}
    (hz : z ∈ Manifold3.brieskornLink p) (t : Circle) :
    WithLp.toLp 2 (fun i => (t : ℂ) ^ brieskornWeight p i * z i) ∈ Manifold3.brieskornLink p := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← h1, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Circle.norm_coe]
  · have h : ∀ i, ((t : ℂ) ^ brieskornWeight p i * z i) ^ p i = (t : ℂ) ^ (∏ j, p j) * z i ^ p i :=
      fun i => by rw [mul_pow, ← pow_mul, mul_comm (brieskornWeight p i), mul_brieskornWeight]
    change ∑ i, ((t : ℂ) ^ brieskornWeight p i * z i) ^ p i = 0
    simp only [h]
    rw [← Finset.mul_sum, h2, mul_zero]

end Published3.BrieskornWeightSanity
