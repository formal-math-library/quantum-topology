/-
Algebras of Frobenius type.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Algebras of Frobenius type

A finite-dimensional algebra `A` over a field `k` is of Frobenius type when the dimension of
each of its irreducible representations divides the dimension of `A`. Kaplansky's sixth
conjecture predicts this for semisimple Hopf algebras when `k` is algebraically closed with
`CharZero k`, and Etingof and Gelaki proved it in the quasitriangular case; both are stated in
`Canon.RingTheory.HopfAlgebra.Kaplansky.Statements`.

## Main definitions

* `Algebra.IsOfFrobeniusType k A`: `dim_k V` divides `dim_k A` for every simple `A`-module `V`.
-/

universe u v

namespace Algebra

/-- A finite-dimensional algebra `A` over a field `k` is *of Frobenius type* if for every simple
left `A`-module `V`, with the vector space structure that it gets from `k`, the dimension of `V`
over `k` divides the dimension of `A` over `k`. A simple module is a quotient of `A`, hence it is
finite-dimensional, and it is enough to let `V` run over the universe of `A`:
`Algebra.Sanity.isOfFrobeniusType_iff` extends the condition to every universe.

See more: etingof-gelaki-some-properties-finite p.2
Convention: the property is defined for any finite-dimensional algebra over any field, as it does not use the coproduct; an irreducible representation is a simple left module. -/
def IsOfFrobeniusType (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V],
    IsSimpleModule A V → Module.finrank k V ∣ Module.finrank k A

end Algebra
