/-
Tests for the Cuntz algebras.
-/
import Canon.Published2.CuntzAlgebra
import Canon.Published2.CuntzFamily.Sanity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for `Published2.CuntzAlgebra`

* Universal property: the Cuntz families in a C*-algebra `B` are the `*`-homomorphisms to `B`.
* Example: the algebra acts on the Hilbert space of the infinite words.
* Values: the generators have norm one, and they are not unitary for two or more letters.
* Degenerate cases: for one letter the algebra is commutative, with a character for every complex
  number of modulus one; for the empty alphabet it is zero.
-/

namespace Published2.CuntzAlgebraSanity

open CuntzAlgebra
open scoped lp

universe u v

variable {ι : Type u} [Fintype ι]

/-- Universal property. For every Cuntz family in a C*-algebra there is exactly one
`*`-homomorphism out of the Cuntz algebra that sends the generators to its members. -/
theorem existsUnique_lift {B : Type v} [CStarAlgebra B] {v : ι → B} (hv : IsCuntzFamily v) :
    ∃! φ : CuntzAlgebra ι →⋆ₐ[ℂ] B, ∀ i, φ (gen i) = v i :=
  ⟨lift hv, lift_gen hv, fun _ h => hom_ext fun i => (h i).trans (lift_gen hv i).symm⟩

/-- Universal property. Every `*`-homomorphism sends the generators to a Cuntz family. -/
theorem isCuntzFamily_map {B : Type v} [CStarAlgebra B] (φ : CuntzAlgebra ι →⋆ₐ[ℂ] B) :
    IsCuntzFamily fun i => φ (gen i) where
  star_mul_self i := by rw [← map_star, ← map_mul, isCuntzFamily_gen.star_mul_self, map_one]
  star_mul_of_ne h := by rw [← map_star, ← map_mul, isCuntzFamily_gen.star_mul_of_ne h, map_zero]
  sum_mul_star := by
    simp only [← map_star, ← map_mul, ← map_sum, isCuntzFamily_gen.sum_mul_star, map_one]

/-- The standard permutative representation of the Cuntz algebra, on the Hilbert space of the
infinite words. -/
noncomputable def words (ι : Type u) [Fintype ι] :
    CuntzAlgebra ι →⋆ₐ[ℂ] (ℓ²(ℕ → ι, ℂ) →L[ℂ] ℓ²(ℕ → ι, ℂ)) :=
  lift (CuntzFamilySanity.isCuntzFamily_prepend ι)

/-- Example. The generator `s i` acts by prepending the letter `i`. -/
theorem words_gen (i : ι) (f : ℓ²(ℕ → ι, ℂ)) : words ι (gen i) f = CuntzWords.prepend i f := by
  rw [words, lift_gen]
  rfl

/-- Value. For an alphabet with a letter the Cuntz algebra is not zero. -/
theorem nontrivial [Nonempty ι] : Nontrivial (CuntzAlgebra ι) := by
  refine ⟨1, 0, fun h => ?_⟩
  have h1 := congrArg (words ι) h
  rw [map_one, map_zero] at h1
  let w : ℕ → ι := fun _ => Classical.arbitrary ι
  have h2 := congrArg (fun f : ℓ²(ℕ → ι, ℂ) => f w)
    (DFunLike.congr_fun h1 (CuntzWords.Sanity.basis w))
  exact one_ne_zero ((CuntzWords.Sanity.basis_apply_self w).symm.trans h2)

/-- Value. The generators have norm one. -/
theorem norm_gen (i : ι) : ‖(gen i : CuntzAlgebra ι)‖ = 1 := by
  have : Nontrivial (CuntzAlgebra ι) := @nontrivial ι _ ⟨i⟩
  have h := CStarRing.norm_star_mul_self (x := (gen i : CuntzAlgebra ι))
  rw [isCuntzFamily_gen.star_mul_self, CStarRing.norm_one] at h
  nlinarith [norm_nonneg (gen i : CuntzAlgebra ι)]

/-- Value. For two or more letters the generators are not unitary. -/
theorem gen_notMem_unitary [Nontrivial ι] (i : ι) : (gen i : CuntzAlgebra ι) ∉ unitary _ := by
  intro h
  have : Nontrivial (CuntzAlgebra ι) := nontrivial
  obtain ⟨j, hj⟩ := exists_ne i
  refine one_ne_zero (α := CuntzAlgebra ι) ?_
  calc (1 : CuntzAlgebra ι) = star (gen j) * (gen i * star (gen i)) * gen j := by
        rw [(Unitary.mem_iff.1 h).2, mul_one, isCuntzFamily_gen.star_mul_self]
    _ = (star (gen j) * gen i) * (star (gen i) * gen j) := by simp only [mul_assoc]
    _ = 0 := by rw [isCuntzFamily_gen.star_mul_of_ne hj, zero_mul]

/-- Degenerate case. For one letter every complex number of modulus one is the value of a
character at the generator. -/
theorem exists_character [Unique ι] (z : Circle) :
    ∃ χ : CuntzAlgebra ι →⋆ₐ[ℂ] ℂ, χ (gen default) = z := by
  have h : IsCuntzFamily fun _ : ι => (z : ℂ) := (CuntzFamilySanity.isCuntzFamily_iff_unitary _).2
    (Unitary.mem_iff.2 ⟨by simp [← Circle.coe_inv_eq_conj], by simp [← Circle.coe_inv_eq_conj]⟩)
  exact ⟨lift h, lift_gen h default⟩

/-- Degenerate case. For the empty alphabet the Cuntz algebra is zero. -/
theorem subsingleton [IsEmpty ι] : Subsingleton (CuntzAlgebra ι) :=
  subsingleton_of_zero_eq_one (by simpa using isCuntzFamily_gen (ι := ι).sum_mul_star)

end Published2.CuntzAlgebraSanity
