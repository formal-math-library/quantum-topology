import Canon.Lemmas.Links2.CuntzAlgebra.Nontrivial
import Canon.Published2.CuntzAlgebra.Sanity
import Canon.Published2.CuntzEndomorphism

/-!
# Tests for the canonical endomorphism of a Cuntz family

It is the endomorphism that the members of the family intertwine with the identity.  On a Cuntz
algebra it is given by its values at the generators, and it moves them if there are two or more.
-/

namespace Published2.CuntzEndomorphismTests

variable {R ι A : Type*} [CommSemiring R] [Fintype ι] [Semiring A] [StarRing A] [Algebra R A]
  {v : ι → A} (hv : IsCuntzFamily v)

/-- The image of `x` is the only element that the members of the family intertwine with `x`. -/
theorem endomorphism_eq_iff (x y : A) :
    hv.endomorphism R x = y ↔ ∀ i, y * v i = v i * x := by
  refine ⟨fun h i => h ▸ hv.sum_conj_mul_apply x i, fun h => ?_⟩
  calc ∑ i, v i * x * star (v i) = y * ∑ i, v i * star (v i) := by
        simp only [← h, Finset.mul_sum, mul_assoc]
    _ = y := by rw [hv.sum_mul_star, mul_one]

/-- For a family with one member `u`, a unitary, the endomorphism is the conjugation by `u`. -/
theorem endomorphism_unique [Unique ι] (x : A) :
    hv.endomorphism R x = v default * x * star (v default) := by
  change ∑ i, v i * x * star (v i) = _
  rw [Fintype.sum_unique]

/-- The image of a member of the family is `v i` moved by one place: `σ (v j) v i = v i v j`. -/
theorem endomorphism_apply_mul (i j : ι) : hv.endomorphism R (v j) * v i = v i * v j :=
  (endomorphism_eq_iff hv (v j) _).1 rfl i

/-- The elements `v i * star (v j)`, which span the algebra of matrices with rows and columns in
`ι`, commute with the range of the endomorphism. -/
theorem commute_endomorphism (i j : ι) (x : A) :
    Commute (v i * star (v j)) (hv.endomorphism R x) := by
  have h := (endomorphism_eq_iff (R := R) hv x _).1 rfl
  have h' : star (v j) * hv.endomorphism R x = x * star (v j) := by
    have h1 := (endomorphism_eq_iff (R := R) hv (star x) _).1 rfl j
    rw [map_star] at h1
    simpa using congrArg star h1
  change v i * star (v j) * _ = _ * (v i * star (v j))
  rw [mul_assoc, h', ← mul_assoc, ← mul_assoc, h]

/-- On the Cuntz algebra it is the endomorphism that sends the generator `s j` to
`∑ i, s i * s j * star (s i)`. -/
theorem endomorphism_eq_lift (κ : Type*) [Fintype κ] :
    ∃ h : IsCuntzFamily fun j : κ => ∑ i, CuntzAlgebra.gen i * CuntzAlgebra.gen j *
      star (CuntzAlgebra.gen i),
      CuntzAlgebra.isCuntzFamily_gen.endomorphism ℂ = CuntzAlgebra.lift h := by
  have h : IsCuntzFamily fun j : κ =>
      CuntzAlgebra.isCuntzFamily_gen.endomorphism ℂ (CuntzAlgebra.gen j) :=
    CuntzAlgebraSanity.isCuntzFamily_map _
  exact ⟨h, CuntzAlgebra.hom_ext fun i => (CuntzAlgebra.lift_gen h i).symm⟩

/-- It moves every generator of a Cuntz algebra with two or more generators. -/
theorem endomorphism_gen_ne {κ : Type*} [Fintype κ] [Nontrivial κ] (j : κ) :
    CuntzAlgebra.isCuntzFamily_gen.endomorphism ℂ (CuntzAlgebra.gen j) ≠ CuntzAlgebra.gen j := by
  intro h
  have hv := CuntzAlgebra.isCuntzFamily_gen (ι := κ)
  obtain ⟨i, hij⟩ := exists_ne j
  have h1 := endomorphism_apply_mul (R := ℂ) hv i j
  have h2 : (CuntzAlgebra.gen i : CuntzAlgebra κ) = 0 := by
    rw [h] at h1
    rw [← one_mul (CuntzAlgebra.gen i), ← hv.star_mul_self j, mul_assoc, h1, ← mul_assoc,
      hv.star_mul_of_ne hij.symm, zero_mul]
  have h3 := hv.star_mul_self i
  rw [h2, mul_zero] at h3
  exact zero_ne_one h3

end Published2.CuntzEndomorphismTests
