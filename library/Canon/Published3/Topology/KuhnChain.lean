/-
The fundamental chain of the cube.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Published3.Topology.KuhnTriangulation
import Mathlib.GroupTheory.Perm.Sign

/-!
# The fundamental chain of the cube

The `n!` simplices of the Kuhn triangulation of the unit `n`-cube, with the signs of their
permutations, add up to a singular chain whose boundary lies in the boundary of the cube. A map
from the cube to a space carries it to a singular chain of the space.

## Main definition

* `Published3.kuhnChain R F`: the singular `n`-chain of a map `F` from the unit `n`-cube, with
  coefficients in `R`.
-/

open CategoryTheory Simplicial Opposite

universe u v

noncomputable section

namespace Published3

/-- The **cube chain** of a continuous map `F` from the unit `n`-cube to a space `X`, with
coefficients in a commutative ring `R`: the singular `n`-chain `∑_π sign(π) F ∘ κ_π` of `X`, where
`π` runs through the permutations of the coordinates and `κ_π` is the affine map from the standard
simplex to the cube with the vertices `0, e_{π 0}, e_{π 0} + e_{π 1}, …`. So the simplices of the
Kuhn triangulation of the cube are counted with the signs that orient them as the cube. For the
identity map it is the fundamental chain of the cube.

See more: standard textbooks -/
def kuhnChain (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {n : ℕ}
    (F : C(Fin n → unitInterval, X)) :
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n :=
  ∑ π : Equiv.Perm (Fin n), Finsupp.single
    ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm (F.comp (kuhnMap π)))
    ((Equiv.Perm.sign π : ℤ) : R)

end Published3
