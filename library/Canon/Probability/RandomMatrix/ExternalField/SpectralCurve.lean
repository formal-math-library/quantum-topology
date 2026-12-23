import Canon.Probability.RandomMatrix.ExternalField
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Complex Filter Topology Manifold
open scoped ContDiff Real

namespace RandomMatrix

namespace ExternalFieldModel

/-- `E^{(0)}` is the leading (`h = 0`) term of the `1/N²` expansion of `E_M^ext` along the family
`ms`: for every `(x, y) ∈ ℂ²`, `E_M^ext(x, y)` of the size-`N` model tends to `E^{(0)}(x, y)` as
`N → ∞` (variables `X 0 = x`, `X 1 = y`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.1-D.2,
Eq. (D-15), unnumbered.
Catalogue: qt-con-spectral-curve-of-a-matrix-model. -/
def IsLeadingSpectralPolynomial (ms : ∀ n, ExternalFieldModel n)
    (E₀ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ x y : ℂ, Tendsto (fun n => (ms n).spectralPolynomial x y) atTop
    (𝓝 (MvPolynomial.eval ![x, y] E₀))

/-- The leading-order spectral curve of the family `ms` of matrix models with an external field:
the compact connected Riemann surface `Σ = X` with meromorphic functions `x, y`, defined by
`E^{(0)}(x, y) = 0` for the leading term `E^{(0)} ≠ 0` of `E_M^ext`. The finite points of `Σ` map
by `(x, y)` onto the affine curve `E^{(0)} = 0`, injectively off a finite set.
Two other declarations carry a curve of the same source.
`TopologicalRecursion.ClassicalSpectralCurve` (module `TopologicalRecursion.BergmanKernel`), with
`TopologicalRecursion.IsBergmanKernel`, is the curve of the source's §3, Eq. (3-1)-(3-2): its
polynomial is irreducible and its branch points are simple, with `y` holomorphic and `dy ≠ 0`
there. `TopologicalRecursion.SpectralCurve` (module
`TopologicalRecursion.Basic`) is the input of the recursion. This structure asks neither that
`E^{(0)}` be irreducible nor a condition at the branch points, and no declaration says that it
gives a curve of either of those kinds.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.1-D.2,
Eq. (D-15), unnumbered.
Catalogue: qt-con-spectral-curve-of-a-matrix-model. -/
structure SpectralCurve (ms : ∀ n, ExternalFieldModel n) (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] where
  /-- The leading polynomial `E^{(0)}(x, y)`. -/
  E₀ : MvPolynomial (Fin 2) ℂ
  /-- `E^{(0)}` is the `h = 0` term of `E_M^ext`. -/
  isLeading : IsLeadingSpectralPolynomial ms E₀
  /-- `E^{(0)} ≠ 0`, so `E^{(0)} = 0` is a curve. -/
  E₀_ne_zero : E₀ ≠ 0
  /-- The function `x`. -/
  x : X → ℂ
  /-- The function `y`. -/
  y : X → ℂ
  /-- `x` is meromorphic. -/
  meromorphicAt_x : ∀ p, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `y` is meromorphic. -/
  meromorphicAt_y : ∀ p, MeromorphicAt (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- Every finite point of `Σ` lies on `E^{(0)} = 0`. -/
  eval_E₀ : ∀ p, AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
    AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
      MvPolynomial.eval ![x p, y p] E₀ = 0
  /-- Every point of `E^{(0)} = 0` is `(x(p), y(p))` for a finite point `p` of `Σ`. -/
  exists_eq_of_eval_eq_zero : ∀ a b : ℂ, MvPolynomial.eval ![a, b] E₀ = 0 →
    ∃ p, AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ x p = a ∧ y p = b
  /-- `(x, y)` is birational onto the curve: injective off a finite set. -/
  exists_finite_injOn : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun p => (x p, y p)) sᶜ

end ExternalFieldModel

/-- The filling fraction `ε = (2πi)⁻¹ ∮_A y dx = (2πi)⁻¹ ∫₀¹ y(A(t)) (x ∘ A)'(t) dt` of the cycle
`A` (read on `[0, 1]`). On the spectral curve `C` with a basis `A_I` of A-cycles, the filling
fractions are `ε_I = fillingFraction C.x C.y (A I)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2.1,
Eq. (D-20).
Catalogue: qt-def-filling-fraction. -/
def fillingFraction {X : Type*} (x y : X → ℂ) (A : ℝ → X) : ℂ :=
  (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, y (A t) * deriv (x ∘ A) t

end RandomMatrix
