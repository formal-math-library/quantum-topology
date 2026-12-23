import Canon.Subfactor.Index
import Canon.VonNeumann.Hyperfinite

/-!
# Subfactors of finite index of a hyperfinite factor of type II₁

In the classification of subfactors by their principal graphs, a subfactor is an inclusion
`N ⊆ M` of factors of type II₁ in which `M` is hyperfinite and the Jones index `[M : N]` is
finite. The two algebras act on one Hilbert space, so that the inclusion is `N ≤ M`.

The notion is narrower than `Subfactor.IsSubfactor`, which puts no condition on the type of the
factors or on the index.

## Main definition

* `Subfactor.IsFiniteIndexHyperfiniteSubfactor N M`: `N ⊆ M` is a subfactor of finite index of
  the hyperfinite factor `M` of type II₁.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pair `N`, `M` of von Neumann algebras on the Hilbert space `H` is a *subfactor of finite
index of a hyperfinite factor of type II₁*: `N` is contained in `M`, both are factors of type
II₁, `M` is hyperfinite, and the Jones index `[M : N]` is finite.

See more: jones-morrison-snyder-index-5 p.6; jones-morrison-snyder-index-5 p.4
Convention: `N` and `M` act on the same Hilbert space, so `N` contains the identity of `M`; any index below infinity is allowed, `1` included, and hyperfiniteness is asked of `M` alone. -/
def IsFiniteIndexHyperfiniteSubfactor (N M : VonNeumannAlgebra H) : Prop :=
  N ≤ M ∧ N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
    VonNeumannAlgebra.jonesIndex N M ≠ ⊤

end Subfactor
