import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra

/-!
# The presentation of the `q`-Weyl algebra

The `q`-Weyl algebra on `Q i`, `E i` is the free algebra modulo the commutation rules of generators
with different indices and of generators of one kind, and `E i * Q i = q * (Q i * E i)`.
-/

noncomputable section

namespace QWeylAlgebra

inductive Rel (R : Type*) [CommRing R] (q : Rˣ) (ι : Type*) :
    FreeAlgebra R (ι ⊕ ι) → FreeAlgebra R (ι ⊕ ι) → Prop
  | QQ (i j : ι) : Rel R q ι (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inl j))
      (FreeAlgebra.ι R (.inl j) * FreeAlgebra.ι R (.inl i))
  | EE (i j : ι) : Rel R q ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inr j))
      (FreeAlgebra.ι R (.inr j) * FreeAlgebra.ι R (.inr i))
  | QE (i j : ι) (h : i ≠ j) : Rel R q ι (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr j))
      (FreeAlgebra.ι R (.inr j) * FreeAlgebra.ι R (.inl i))
  | EQ (i : ι) : Rel R q ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inl i))
      (algebraMap R _ (q : R) * (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr i)))

end QWeylAlgebra

variable (R : Type*) [CommRing R] (q : Rˣ) (ι : Type*)

abbrev QWeylAlgebra := RingQuot (QWeylAlgebra.Rel R q ι)

end
