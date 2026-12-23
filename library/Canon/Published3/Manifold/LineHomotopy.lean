/-
The homotopy operator on the forms of a product with the line.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration in the direction of time

## Main definitions

* `Published3.lineHomotopy I a η`: the form on `M × ℝ` that integrates `η` in the direction of time
  from `a` to the present.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {q : ℕ}

/-- The **homotopy operator** of the product of a manifold `M` with the line: from a form `η` of
degree `q + 1` on `M × ℝ` it makes the form of degree `q` whose value at `(x, t)` is the integral
over the times `s` from `a` to `t` of the contraction of `η` at `(x, s)` with the unit vector of
time, the tangent vectors at `(x, t)` being moved to `(x, s)` along the line.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: standard notion (Kycia, The Poincare lemma, antiexact forms, and fermionic quantum harmonic
oscillator, arXiv:1908.02349, Definition 1; Wikipedia, Poincaré lemma)
Convention: the unit vector of time stands first, so that `d K η + K d η = η - π^* i_a^* η`; with it in the last place, as for Bott and Tu, the sign changes by `(-1) ^ q`; `η` is any family of forms, meant smooth, and where it is not integrable along the line the value is the default `0`. -/
noncomputable def lineHomotopy (a : ℝ)
    (η : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin q]→L[ℝ] ℝ := fun p =>
  show (E × ℝ) [⋀^Fin q]→L[ℝ] ℝ from
    ∫ s in a..p.2, (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from η (p.1, s)).curryLeft (0, 1)

end Published3
