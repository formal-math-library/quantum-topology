import Canon.Subfactor.PrincipalGraph
import Canon.Subfactor.Index

/-!
# The principal graph of a subfactor

For an inclusion `N ⊆ M` of factors of type II₁ of finite index, with Jones tower
`N ⊆ M ⊆ M₁ ⊆ ⋯`, the principal graph is the pointed graph of the tower of relative commutants
`N′ ∩ M_{k-1}`: its vertices at level `k` are the blocks of `N′ ∩ M_{k-1}` that are new at that
level, and the edges record how a block of one level sits in the blocks of the next.

The relative commutant `N′ ∩ M_{k-1}` is the algebra of the bimodule maps of a tensor power
`M ⊗_N ⋯ ⊗_N M`, over `N` on both sides when `k` is even and over `N` and `M` when `k` is odd.
So the blocks are the irreducible sub-bimodules of the tensor powers up to isomorphism, and this
file states the notion for a pair of von Neumann algebras on one Hilbert space through the graph
of bimodules `Subfactor.IsPrincipalGraph` of the subalgebra `N` of the complex algebra `M`.

## Main definition

* `VonNeumannAlgebra.IsPrincipalGraph N M Γ`: the pointed graph `Γ` is the principal graph of
  the inclusion `N ⊆ M` of factors of type II₁ of finite index.
-/

open scoped ENNReal

namespace VonNeumannAlgebra

universe v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pointed graph `Γ` is the principal graph of the inclusion `N ⊆ M` of factors of type II₁
of finite index. The predicate holds when `N` and `M` are factors of type II₁ on the Hilbert
space `H`, `N ⊆ M`, the Jones index `[M : N]` is finite, and `Γ` is the principal graph, in the
sense of `Subfactor.IsPrincipalGraph`, of the subalgebra of the complex algebra `M` that
consists of the elements of `N`. So the vertices of `Γ` are labelled by the irreducible `N`-`N`
and `N`-`M` sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`, one vertex for each isomorphism
class, the edges count maps of `N`-`N` bimodules, and the base vertex is the class of the
`N`-`N` bimodule `N`.

See more: jones-planar-algebras-i p.68
See more: jones-planar-algebras-i p.69
Convention: the graph of the blocks of the relative commutants `N′ ∩ M_{k-1}` is taken in its form by bimodules: `N′ ∩ M_{k-1}` is the algebra of bimodule maps of a tensor power of `M` over `N`, its blocks outside the ideal of the Jones projection are the classes of irreducible sub-bimodules that do not occur two levels earlier, and `dim (p P_{k+1} q)` is the dimension of a space of bimodule maps; outside factors of type II₁ of finite index the predicate is false. -/
def IsPrincipalGraph (N M : VonNeumannAlgebra H) {V : Type v} (Γ : PointedGraph V) : Prop :=
  N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ ∧
    Subfactor.IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ

end VonNeumannAlgebra
