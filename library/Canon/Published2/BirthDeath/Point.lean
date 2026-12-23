import Canon.Manifold.Morse
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Birth–death points of a one-parameter family of functions

In a generic family `F t` of functions on a manifold a degenerate critical point is of the simplest
kind: two non-degenerate critical points of consecutive indices are born or die there.

## Main definitions

* `Published2.BirthDeath.IsBirthDeathPoint I F s x`: the family `F` has a birth–death point at the
  time `s` and the point `x`.
-/

open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The family `F t` of real functions on the manifold `M` has a **birth–death point** at the time
`s` and the point `x`.  The family is smooth near `(s, x)`, and `x` is an interior critical point of
`F s`.  The kernel of the Hessian of `F s` at `x` is a line, spanned by a vector `v`; the third
derivative of `F s` in the direction `v` is not zero, and neither is the derivative in `t`, at the
time `s`, of the derivative of `F t` at `x` along `v`.

See more: lurie-classification-tft-cobordism-hypothesis p.76
See more: schommer-pries-thesis-2d-extended-tqft p.39
See more: schommer-pries-thesis-2d-extended-tqft p.40
Convention: the Hessian and the third derivative are read in the preferred chart at `x`; any other chart gives the same notion. -/
def IsBirthDeathPoint [FiniteDimensional ℝ E] [IsManifold I ∞ M] (F : ℝ → M → ℝ) (s : ℝ) (x : M) :
    Prop :=
  ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (s, x) ∧
    I.IsInteriorPoint x ∧ Manifold.IsCriticalPoint I (F s) x ∧ ∃ v : E, v ≠ 0 ∧
      LinearMap.ker (Manifold.chartHessianB I (F s) x : E →ₗ[ℝ] E →L[ℝ] ℝ) = ℝ ∙ v ∧
      iteratedDeriv 3 (fun r : ℝ => F s ((extChartAt I x).symm (extChartAt I x x + r • v))) 0 ≠ 0 ∧
      deriv (fun t : ℝ => (mfderiv I 𝓘(ℝ, ℝ) (F t) x v : ℝ)) s ≠ 0

end Published2.BirthDeath
