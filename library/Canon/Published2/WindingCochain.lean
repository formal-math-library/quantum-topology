import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Published2.Winding.Basic

/-!
# The winding cochain of a complex function and the cocycle of its zeros

Along a path on which a complex function has no zeros it makes a number of turns about the origin.
Around the boundary of a triangle this number is an integer, which counts the zeros inside.  In this
way the zeros of the function are recorded by a singular 2-cocycle.

## Main definitions

* `Published2.WindingCochain.windingCochain f`: the number of turns of `f` along singular
  1-simplices.
* `Published2.WindingCochain.zeroCocycle f`: its coboundary.
-/

open AlgebraicTopology SingularSimplex

noncomputable section

namespace Published2.WindingCochain

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The **winding cochain** of a continuous complex function `f` on the space `X`: the real singular
1-cochain whose value on a singular 1-simplex `σ` on which `f` has no zeros is the number of turns
that `f` makes about `0` along `σ`, from the vertex `0` to the vertex `1`.  On the simplices with
zeros of `f` its value is zero.

See more: standard textbooks
Convention: counterclockwise turns are positive, and part of a turn counts as a fraction -/
def windingCochain (f : C(X, ℂ)) : singularCochain X ℝ 1 := fun σ =>
  if h : ∀ t, f (edgePath σ t) ≠ 0 then
    Winding.windingNumber 0 ⟨fun t => ⟨f (edgePath σ t), h t⟩, by fun_prop⟩
  else 0

/-- The **obstruction cocycle** of a continuous complex function `f` on the space `X`, which records
its zeros: the coboundary of the winding cochain of `f`.  On a singular 2-simplex without zeros of
`f` on the edges its value is the winding number of `f` along the boundary, an integer.  This is
zero if `f` has no zeros on the simplex.

See more: standard textbooks
Convention: on simplices with zeros of `f` on an edge the value depends on the extension by zero -/
def zeroCocycle (f : C(X, ℂ)) : singularCochain X ℝ 2 :=
  singularCoboundary ℝ X ℝ 1 (windingCochain f)

end Published2.WindingCochain
