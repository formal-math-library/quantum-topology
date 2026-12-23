import Canon.Subfactor.PrincipalGraph
import Canon.Subfactor.Index
import Canon.PrincipalGraph.Norm

/-!
# Amenable subfactors

For a subfactor `N ≤ M` of finite index with principal graph `Γ` one always has
`‖Γ‖² ≤ [M : N]`. The subfactor is called amenable when equality holds; this is the analogue for
subfactors of Kesten's criterion for the amenability of a discrete group.

## Main definitions

* `Subfactor.GraphNormSqEqIndex N M`: the squared norm of the principal graph is the index, for
  any pair of von Neumann algebras.
* `Subfactor.IsAmenable N M`: `N ≤ M` is an amenable inclusion of factors of type II₁ of finite
  index.
-/

open scoped ENNReal

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The square of the norm of the principal graph is the Jones index, for a pair of von Neumann
algebras `N` and `M`: some pointed graph `Γ` is the principal graph of `N`, seen as a subalgebra
of the algebra `M`, and `‖Γ‖² = [M : N]` in `[0, ∞]`. -/
def GraphNormSqEqIndex (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (V : Type) (Γ : PointedGraph V),
    IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ ∧
      Γ.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M

/-- The inclusion `N ≤ M` of factors of type II₁ of finite Jones index is *amenable*: the square
of the norm of its principal graph is its index. In detail, some pointed graph `Γ` is the
principal graph of `N`, seen as a subalgebra of the algebra `M`, and `‖Γ‖² = [M : N]`.

See more: banica-principles-operator-algebras p.372
Convention: the principal graph is fixed up to isomorphism and isomorphic graphs have the same norm, so any principal graph may be used; its vertices are taken in a type of the lowest universe, since the principal graph of an inclusion of finite index is countable. -/
def IsAmenable (N M : VonNeumannAlgebra H) : Prop :=
  N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤ ∧
    GraphNormSqEqIndex N M

end Subfactor
