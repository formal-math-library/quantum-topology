/-
Vogel's element `ω` of his algebra `Λ`.
-/
import Canon.Jacobi.VogelElements
import Canon.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.VogelLadderLambda

/-!
# Vogel's element `ω`

The character of Vogel's algebra `Λ` for a simple Lie superalgebra with Vogel's parameters `α`,
`β`, `γ` takes the element `t` to `α + β + γ`.  The element `ω` of degree three is the combination
of `t ^ 3` and `x_3` on which it takes the value `(t + α) (t + β) (t + γ)`.

## Main definitions

* `Published3.Jacobi.vogelOmega`: the element `ω = 2/3 (4 t ^ 3 - x_3)` of `Λ`.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi

/-- Vogel's element `ω` of the algebra `Λ`: the element of degree three given by
`ω = 2/3 (4 t ^ 3 - x_3)`, so that `x_3 = 4 t ^ 3 - 3/2 ω`.  Here `t` is the class of the triangle
and `x_3` that of the ladder with three rungs, and the power is taken for the product of `Λ`.  On
`ω` the character of `Λ` for a simple Lie superalgebra with Vogel's parameters `α`, `β`, `γ` takes
the value `(t + α) (t + β) (t + γ)`, where `t = α + β + γ`.

See more: P. Vogel, Algebraic structures on modules of diagrams, J. Pure Appl. Algebra 215 (2011)
Convention: the coefficients are rational, as in `Jacobi.Lambda`. -/
def vogelOmega : Lambda :=
  (2 / 3 : ℚ) • (4 • (⟨vogelT, Diagram.triangle_cls_mem_lambda⟩ : Lambda) ^ 3 -
    ⟨vogelX 3, vogelX_mem_lambda 3⟩)

end Published3.Jacobi

end
