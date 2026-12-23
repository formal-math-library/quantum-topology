/-
The PI-degree of an algebra over a field.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing

/-!
# PI-degree of an algebra over a field

For an algebra `A` over a field with centre `Z`, the PI-degree of `A` is read off from the
dimension of `A` after extending scalars from `Z` to its field of fractions.
-/

open scoped TensorProduct

/-- The PI-degree of an algebra `A` over a field `k`.  Write `Z` for the centre of `A` and `Q` for
the field of fractions of `Z`.  When `A` is finitely generated as an algebra, prime, and finitely
generated as a module over `Z`, the dimension of the `Q`-vector space `Q ⊗[Z] A` is the square of
a positive natural number, and the PI-degree of `A` is that number.  The definition takes the
integer square root of this dimension, for every algebra.

See more: korinman-unicity-reduced-stated p.2
Convention: for an algebra that is not finitely generated, prime and a finite module over its centre the value is a default, not claimed to be a PI-degree: the integer part of the square root of the dimension of `Q ⊗[Z] A` over the total ring of fractions `Q` of `Z`, and zero when that dimension is infinite; `k` need not be algebraically closed -/
noncomputable def Algebra.piDegree (k A : Type*) [Field k] [Ring A] [Algebra k A] : ℕ :=
  Nat.sqrt (Module.finrank (FractionRing (Subalgebra.center k A))
    (FractionRing (Subalgebra.center k A) ⊗[Subalgebra.center k A] A))
