import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Published2.Winding.Basic

/-!
# The change of the logarithm along a chain

For a continuous function without zeros on a space, the change of its logarithm along singular
1-simplices extends to singular 1-chains by additivity.  Its imaginary part is the change of the
argument; along a cycle it is `2πi` times a winding number about zero.

## Main definitions

* `Published2.LogarithmChange.alongChain f`: the change of the logarithm of `f` along singular
  1-chains.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace Published2.LogarithmChange

/-- The **change of the logarithm of `f` along singular 1-chains** of the space `X`, for a
continuous function `f` on `X` with complex values and without zeros: the additive map on chains
with integer coefficients whose value on a singular 1-simplex `σ` is the change of the logarithm
along the path `f ∘ σ`, run from the vertex `0` to the vertex `1`. That is the path whose value at
the time `t` is the value of `f ∘ σ` at the point with the barycentric coordinates `(1 - t, t)`:
Mathlib's homeomorphism `stdSimplexHomeomorphUnitInterval` takes a point to its coordinate with the
index `1`, so the vertex `0` to `0` and the vertex `1` to `1`.

See more: standard textbooks -/
def alongChain {X : Type u} [TopologicalSpace X] (f : C(X, {z : ℂ // z ≠ 0})) :
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of X)).X 1 →ₗ[ℤ] ℂ :=
  singularChainEval ℤ 1 fun s =>
    Winding.logChange (f.comp ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) s).comp
      (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2)))))

end Published2.LogarithmChange
