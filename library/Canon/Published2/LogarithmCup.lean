/-
The cup product of the logarithm increments of two functions without zeros.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Published2.LogarithmChange
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The cup product of two logarithm increments

The change of the logarithm of a function without zeros along singular simplices is a singular
1-cocycle with complex values.  The cup product of the cocycles of two such functions is a
2-cocycle, which is evaluated on singular 2-chains.

## Main definition

* `Published2.LogarithmCup.alongChain f g`: the value of the cup product of the logarithm increments
  of `f` and `g` on singular 2-chains.
-/

universe u

open CategoryTheory Simplicial AlgebraicTopology

noncomputable section

namespace Published2.LogarithmCup

variable {X : Type u} [TopologicalSpace X]

/-- The **logarithm increment** of a function `f` without zeros, as a singular 1-cochain: its value
on a singular 1-simplex is the change of the logarithm of `f` along the simplex. -/
def increment (f : C(X, {z : ℂ // z ≠ 0})) : singularCochain X ℂ 1 :=
  fun σ => LogarithmChange.alongChain f (singularSimplexChain ℤ σ)

/-- The **cup product of the logarithm increments** of two continuous functions `f` and `g` without
zeros on the space `X`, evaluated on singular 2-chains with integer coefficients: the additive map
whose value on a singular 2-simplex with the vertices `v_0`, `v_1`, `v_2` is the change of the
logarithm of `f` along the edge from `v_0` to `v_1` times the change of the logarithm of `g` along
the edge from `v_1` to `v_2`.

See more: standard textbooks -/
def alongChain (f g : C(X, {z : ℂ // z ≠ 0})) :
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of X)).X 2 →ₗ[ℤ] ℂ :=
  singularChainEval ℤ 2 (cochainCup (LinearMap.mul ℂ ℂ) 1 1 (increment f) (increment g))

end Published2.LogarithmCup
