import Canon.Subfactor.PrincipalGraph
import Canon.Subfactor.Index

/-!
# The dual principal graph of a subfactor

For an inclusion `N ⊆ M` of factors of type II₁ of finite index, with basic construction `M₁`,
the dual principal graph is the principal graph of `M ⊆ M₁`. Its even vertices are the
irreducible `M`-`M` bimodules and its odd vertices the irreducible `M`-`N` bimodules that occur
in the tensor powers `M ⊗_N ⋯ ⊗_N M`; the base vertex is the `M`-`M` bimodule `M`.

This file states the notion for a pair of von Neumann algebras on one Hilbert space, through
the graph of bimodules `Subfactor.IsDualPrincipalGraph` of the subalgebra `N` of the complex
algebra `M`.

## Main definition

* `VonNeumannAlgebra.IsDualPrincipalGraph N M Γ`: the pointed graph `Γ` is the dual principal
  graph of the inclusion `N ⊆ M` of factors of type II₁ of finite index.
-/

open scoped ENNReal

namespace VonNeumannAlgebra

universe v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pointed graph `Γ` is the dual principal graph of the inclusion `N ⊆ M` of factors of
type II₁ of finite index. The predicate holds when `N` and `M` are factors of type II₁ on the
Hilbert space `H`, `N ⊆ M`, the Jones index `[M : N]` is finite, and `Γ` is the dual principal
graph, in the sense of `Subfactor.IsDualPrincipalGraph`, of the subalgebra of the complex
algebra `M` that consists of the elements of `N`. So the vertices of `Γ` are labelled by the
irreducible `M`-`M` and `M`-`N` sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`, one vertex
for each isomorphism class, the edges count maps of `M`-`N` bimodules, and the base vertex is
the class of the `M`-`M` bimodule `M`.

See more: standard textbooks
Convention: the principal graph of `M ⊆ M₁` is taken in its form by bimodules over `N ⊆ M`, without the basic construction `M₁`: `M₁` is `M ⊗_N M` as an `M`-`M` bimodule, and `M`-`M₁` bimodules correspond to `M`-`N` bimodules; outside factors of type II₁ of finite index the predicate is false. -/
def IsDualPrincipalGraph (N M : VonNeumannAlgebra H) {V : Type v} (Γ : PointedGraph V) : Prop :=
  N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ ∧
    Subfactor.IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ

end VonNeumannAlgebra
