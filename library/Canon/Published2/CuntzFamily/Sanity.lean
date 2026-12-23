/-
Tests for Cuntz families.
-/
import Canon.Published2.CuntzAlgebra
import Canon.Published2.CuntzFamily
import Canon.Published2.CuntzWords.Sanity
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for `Published2.IsCuntzFamily`

* Example: the isometries that prepend a letter to the infinite words.
* Non-examples: in a commutative ring there is no family with two members, and among the complex
  matrices neither, so that the family needs a space of infinite dimension.
* Values: a family with one member is a unitary, and the words of a given length in the members of a
  family are isometries with orthogonal ranges.
* Link: in a C*-algebra the orthogonality of the ranges is automatic.
-/

namespace Published2.CuntzFamilySanity

open scoped lp

/-- Example. The isometries that prepend a letter to the infinite words are a Cuntz family. -/
theorem isCuntzFamily_prepend (ι : Type*) [Fintype ι] :
    IsCuntzFamily fun i : ι => (CuntzWords.prepend i).toContinuousLinearMap where
  star_mul_self i := ContinuousLinearMap.ext fun f => CuntzWords.Sanity.strip_prepend_self i f
  star_mul_of_ne h := ContinuousLinearMap.ext fun f => CuntzWords.Sanity.strip_prepend_of_ne h f
  sum_mul_star := ContinuousLinearMap.ext fun f =>
    (by simp; rfl :
      (∑ i : ι, (CuntzWords.prepend i).toContinuousLinearMap *
        star (CuntzWords.prepend i).toContinuousLinearMap) f =
          ∑ i, CuntzWords.prepend i (CuntzWords.strip i f)).trans
      (CuntzWords.Sanity.sum_prepend_strip f)

variable {ι A : Type*} [Fintype ι]

/-- Non-example. A commutative ring other than zero has no Cuntz family with two members. -/
theorem not_isCuntzFamily_of_comm [CommRing A] [StarRing A] [Nontrivial A] [Nontrivial ι]
    (v : ι → A) : ¬ IsCuntzFamily v := fun h => by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine one_ne_zero (α := A) ?_
  calc (1 : A) = (star (v i) * v i) * (star (v j) * v j) := by
        rw [h.star_mul_self, h.star_mul_self, one_mul]
    _ = (star (v i) * v j) * (star (v j) * v i) := by ring
    _ = 0 := by rw [h.star_mul_of_ne hij, zero_mul]

/-- Non-example. No two or more complex matrices of a given size are a Cuntz family. -/
theorem not_isCuntzFamily_matrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Nontrivial ι] (v : ι → Matrix n n ℂ) : ¬ IsCuntzFamily v := fun h => by
  have h1 := congrArg Matrix.trace h.sum_mul_star
  simp only [Matrix.trace_sum, Matrix.trace_mul_comm (v _), h.star_mul_self, Matrix.trace_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card ι = 1 := by
    exact_mod_cast (mul_eq_right₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h1
  exact (Fintype.one_lt_card (α := ι)).ne' h2

/-- Value. A Cuntz family with one member is a unitary. -/
theorem isCuntzFamily_iff_unitary [Semiring A] [StarRing A] [Unique ι] (u : A) :
    IsCuntzFamily (fun _ : ι => u) ↔ u ∈ unitary A := by
  refine ⟨fun h => Unitary.mem_iff.2 ⟨h.star_mul_self default, ?_⟩, fun h => ⟨fun _ => ?_, ?_, ?_⟩⟩
  · simpa using h.sum_mul_star
  · exact Unitary.star_mul_self_of_mem h
  · exact fun hij => (hij (Subsingleton.elim _ _)).elim
  · simpa using Unitary.mul_star_self_of_mem h

/-- Link. In a C*-algebra a Cuntz family is a family of isometries whose range projections add up
to one. -/
theorem isCuntzFamily_iff [CStarAlgebra A] (v : ι → A) :
    IsCuntzFamily v ↔ (∀ i, star (v i) * v i = 1) ∧ ∑ i, v i * star (v i) = 1 :=
  ⟨fun h => ⟨h.star_mul_self, h.sum_mul_star⟩, fun h => .of_isometry h.1 h.2⟩

/-- Value. The products of the members along two words of the same length are isometries, with
orthogonal ranges if the words differ. -/
theorem star_prod_mul_prod [Semiring A] [StarRing A] [DecidableEq ι] {v : ι → A}
    (h : IsCuntzFamily v) : ∀ {p q : List ι}, p.length = q.length →
      star (p.map v).prod * (q.map v).prod = if p = q then 1 else 0
  | [], [], _ => by simp
  | i :: p, j :: q, hpq => by
    have ih := star_prod_mul_prod h (Nat.succ.inj hpq)
    have h1 : star ((i :: p).map v).prod * ((j :: q).map v).prod =
        star (p.map v).prod * (star (v i) * v j) * (q.map v).prod := by
      simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
    rw [h1]
    rcases eq_or_ne i j with rfl | hij
    · rw [h.star_mul_self, mul_one, ih]
      simp
    · rw [h.star_mul_of_ne hij, mul_zero, zero_mul, if_neg fun e => hij (List.cons.inj e).1]

end Published2.CuntzFamilySanity
