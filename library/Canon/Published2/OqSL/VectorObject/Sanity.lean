import Canon.Published2.OqSL.VectorObject
import Canon.VerlindeSL.Category.Sanity

/-!
# Tests for the vector object of the Verlinde category of `SL_n`

When it is zero, its endomorphisms, its degree for the grading by the characters of the centre, and
its tensor square for `n = 2` at level one.
-/

namespace Published2.OqSL.VectorObjectSanity

open CategoryTheory MonoidalCategory VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- It is zero exactly when the order of `q ^ 2` is a divisor of `n` other than `1`; so it is not
zero at the positive levels. -/
theorem isZero_vectorObject_iff (hn : 0 < n) : Limits.IsZero (vectorObject q n) ↔
    orderOf ((q : ℂ) ^ 2) ≠ 1 ∧ orderOf ((q : ℂ) ^ 2) ∣ n :=
  VerlindeSL.Sanity.isZero_vector_iff_orderOf hn

/-- Its endomorphisms are the scalars. -/
theorem end_vectorObject (hq : (q : ℂ) ^ 2 ≠ 1) (f : vectorObject q n ⟶ vectorObject q n) :
    ∃ c : ℂ, f = c • 𝟙 (vectorObject q n) :=
  VerlindeSL.Sanity.end_vector hq f

/-- The centre of `SL_n` acts on it through the generator of its group of characters. -/
theorem grading_vectorObject [NeZero n] :
    (grading q n).component (Multiplicative.ofAdd 1) (vectorObject q n) :=
  VerlindeSL.Sanity.grading_vector

/-- For `n = 2` it is inverse to itself exactly when `q ^ 2` is a primitive cube root of unity, at
level one. -/
theorem vectorObject_tensor_self_iff (q : ℂˣ) :
    Nonempty (vectorObject q 2 ⊗ vectorObject q 2 ≅ 𝟙_ (Ver q 2).1) ↔
      (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0 :=
  VerlindeSL.Sanity.vector_tensor_vector_iso_unit_iff q

end Published2.OqSL.VectorObjectSanity
