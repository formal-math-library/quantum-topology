/-
The odd vertices of the dual principal graph: bimodules with the larger algebra on the left.
-/
import Canon.Subfactor.EvenPart

/-!
# The odd bimodules of the dual principal graph

For a subfactor `N ⊂ M` the bimodules with `M` acting on the left and `N` on the right are the
duals of the `N`-`M`-bimodules of `Subfactor.OddBimod`.

## Main definitions

* `Published2.IsDualOddBimodule N`: the `M`-`N`-bimodules of the standard invariant.
-/

noncomputable section

open CategoryTheory Subfactor

open scoped TensorProduct

universe w u

namespace Published2

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-- The `M`-`N`-bimodule `Y` belongs to the standard invariant of the subalgebra `N` of `M`: it is
a direct summand of the tensor product `M ⊗_N X` of the `M`-`N`-bimodule `M` with an even
`N`-`N`-bimodule `X`, one of those that the `N`-`N`-bimodule `M` generates.

See more: jones-morrison-snyder-index-5 p.8
Convention: algebraic bimodules, for a subalgebra of an algebra over any commutative ring; the source has factors of type II₁ and finite index. -/
def IsDualOddBimodule (N : Subalgebra k M) : ObjectProperty (ModuleCat.{u} (M ⊗[k] Nᵐᵒᵖ)) :=
  fun Y => ∃ X : BimodCatB k N, IsEvenBimodule N X ∧ Nonempty (Retract Y
    (bimodTensor (A := M) (B := N) (C := N) (algBimod (AlgHom.id k M) N.val) X.toModuleCat))

end Published2

end
