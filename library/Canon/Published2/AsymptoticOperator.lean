/-
The asymptotic operator of a Cauchy-Riemann operator on the strip, and when it is nondegenerate.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Asymptotic operators

On the strip `[0, 1] × ℝ`, with the coordinates `(s, t)`, consider an operator
`ξ ↦ ∂ξ/∂s + J ∂ξ/∂t + B ξ` whose coefficients depend on `s` alone, as those of the linearised
equation of holomorphic strips do at the ends.  As `J² = -1` it is `J (∂/∂t - A)`, where
`A = J (d/ds + B)` acts on paths `[0, 1] → V`.  This *asymptotic operator* decides whether the
operator on the strip is a Fredholm operator: that is so when `A` is *nondegenerate*, which means
that zero is no eigenvalue of `A` on the paths with the given boundary conditions.

## Main definitions

* `Published2.AsymptoticOperator.asymptoticOperator J B`: the operator `ξ ↦ J (dξ/ds + B ξ)`.
* `Published2.AsymptoticOperator.IsNondegenerate J B F₀ F₁`: it has no kernel on the paths from `F₀`
  to `F₁`.
-/

open Set

noncomputable section

namespace Published2.AsymptoticOperator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *asymptotic operator* of a Cauchy-Riemann operator `∂/∂s + J ∂/∂t + B` on the strip
`[0, 1] × ℝ`, the coefficients `J` and `B` depending on `s` alone: it carries the path `ξ` in `V`,
given on `[0, 1]`, to the path `J (dξ/ds + B ξ)`.

See more: standard textbooks
Convention: `s` runs through the width of the strip and `t` is the time, so that the operator on the strip is `J` times `∂/∂t` minus the asymptotic operator; derivatives at `0` and `1` are one-sided. -/
def asymptoticOperator (J B : ℝ → V →L[ℝ] V) (ξ : ℝ → V) (s : ℝ) : V :=
  J s (derivWithin ξ (Icc 0 1) s + B s (ξ s))

/-- The asymptotic operator `J (d/ds + B)` with the boundary conditions `F₀` at `s = 0` and `F₁` at
`s = 1` is *nondegenerate*: zero is not an eigenvalue of it, that is, the only continuously
differentiable path `ξ` on `[0, 1]` from `F₀` to `F₁` that it sends to zero is zero.

See more: standard textbooks -/
def IsNondegenerate (J B : ℝ → V →L[ℝ] V) (F₀ F₁ : Submodule ℝ V) : Prop :=
  ∀ ξ : ℝ → V, ContDiffOn ℝ 1 ξ (Icc 0 1) → ξ 0 ∈ F₀ → ξ 1 ∈ F₁ →
    (∀ s ∈ Icc (0 : ℝ) 1, asymptoticOperator J B ξ s = 0) → ∀ s ∈ Icc (0 : ℝ) 1, ξ s = 0

end Published2.AsymptoticOperator
