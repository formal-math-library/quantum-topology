/-
Subspaces that a ring of operators carries into themselves up to finite dimension.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.LinearMap.FiniteRange

/-!
# Almost stable subspaces

In Tate's theory of residues a commutative algebra `R` over a field acts on a vector space `V`, for
instance the field of the formal Laurent series on itself, and the subspace `A`, for instance the
ring of the power series, is stable under the elements of `R` up to finite dimension.

## Main definition

* `Published3.IsAlmostStable R A`: the subspace `A` is almost stable under `R`.
-/

namespace Published3

/-- The subspace `A` of the `R`-module `V` is **almost stable** under the algebra `R` over the field
`k`: for every `f` in `R` the space `(f A + A) / A`, which is the image of `f A` in `V / A`, has
finite dimension over `k`.  This is Tate's condition `f A < A`.

See more: standard notion (J. Tate, Residues of differentials on curves, Section 1) -/
def IsAlmostStable {k : Type*} [Field k] (R : Type*) [CommRing R] [Algebra k R] {V : Type*}
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] (A : Submodule k V) : Prop :=
  ∀ f : R, (A.mkQ ∘ₗ Algebra.lsmul k k V f ∘ₗ A.subtype).HasFiniteRange

end Published3
