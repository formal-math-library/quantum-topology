import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.Probability.RandomMatrix.TwoMatrixModel

open Complex Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace RandomMatrix

/-- The coefficients `c_g` of a large-`n` expansion `f(N) = Σ_g c_g n(N)^{2-2g}`, read off in turn:
`c_g = lim_{N→∞} n(N)^{2g-2} (f(N) - Σ_{h<g} c_h n(N)^{2-2h})`. When `n(N) → ∞` and `f(N)` is
`n(N)²` times a polynomial in `n(N)⁻²`, these are its coefficients (zero beyond its degree).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-23).
Catalogue: qt-def-genus-g-free-energy-of-the-two-matrix-model. -/
def genusExpansionCoeff (n f : ℕ → ℂ) (g : ℕ) : ℂ :=
  limUnder atTop fun N => n N ^ (2 * (g : ℤ) - 2) *
    (f N - ∑ h : Fin g, n N ^ (2 - 2 * (h : ℤ)) * genusExpansionCoeff n f h)
termination_by g
decreasing_by all_goals exact Fin.isLt _

namespace TwoMatrixModel

variable (m : TwoMatrixModel)

/-- The same model with every filling `n_i` replaced by `N n_i`: the filling ratios `n_i/n` are
unchanged and the total size becomes `N n`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-23).
Catalogue: qt-def-genus-g-free-energy-of-the-two-matrix-model. -/
def scaleFilling (N : ℕ) : TwoMatrixModel :=
  { m with filling := fun i => N * m.filling i }

/-- `B_{k,g}`: the coefficient of `n^{2-2g}` in the large-`n` expansion of `B_k`, the `T^k`
coefficient of `F_2MM`, at the filling ratios `n_i/n` of `m` (fillings `N n_i`, `N → ∞`). For
`k ≥ 1`, `B_k` is the `T^k` coefficient of `freeEnergy`, which depends only on `Z/Z₀`. For `k = 0`,
`B_0 = -ln Z₀` is taken on the branch `-Σ_{j<i} n_i n_j (ln(X_i - X_j) + ln(Y_i - Y_j))` with the
principal `ln` of each factor, which is `n²` times a constant; the principal `ln` of
`Z₀ = Π_{j<i} ((X_i - X_j)(Y_i - Y_j))^{n_i n_j}` is not polynomial in the fillings unless `Z₀`
stays on the principal sheet.
The source (p. 51) defines `B_{k,g}` through the expansion of `B_k` in powers of `(n/T)^{2-2g}`,
as functions of the `ε_i = T n_i/n`. The normalisation here is not the printed one: the printed
`B_{k,g}` multiplies `(n/T)^{2-2g}` and is a function of the `ε_i = T n_i/n`; this declaration is
the coefficient of `n^{2-2g}`, a number attached to the ratios `n_i/n`, with no power of `T`.
How the two are related is derived here, not stated in the source; it reads (10-22) as an
identity for every `T` in which `B_k` does not depend on `T`: the printed `B_{k,g}` at
`ε_i = T n_i/n` is then `T^{2-2g}` times this coefficient, so that this coefficient is the printed
function at `ε_i = n_i/n` (`T = 1`). The source gives no value of `B_{k,g}` for a particular
model.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-23).
Catalogue: qt-def-genus-g-free-energy-of-the-two-matrix-model. -/
def freeEnergyGenusCoeff (k g : ℕ) : ℂ :=
  genusExpansionCoeff (fun N => ((m.scaleFilling N).size : ℂ)) (fun N => if k = 0 then
      -∑ i, ∑ j, if j < i then
        (((m.scaleFilling N).filling i * (m.scaleFilling N).filling j : ℕ) : ℂ) *
          (log (m.saddleX i - m.saddleX j) + log (m.saddleY i - m.saddleY j)) else 0
    else PowerSeries.coeff k (m.scaleFilling N).freeEnergy) g

/-- The genus-`g` free energy of the two-matrix model: the power series in `T` whose `k`-th
coefficient is `freeEnergyGenusCoeff k g`.
The source (p. 51) defines it as a series in `T` with coefficients `B_{k,g}`. The coefficients
here are those of `freeEnergyGenusCoeff` (the coefficient of `n^{2-2g}` at fixed `n_i/n`), not the
printed `B_{k,g}(ε_1, …, ε_d)` (the coefficient of `(n/T)^{2-2g}` at fixed `ε_i = T n_i/n`). By
the relation given at `freeEnergyGenusCoeff` (derived here, not stated in the source), the printed
series at fixed ratios `n_i/n` is `T^{2-2g}` times this one: equal to it at `g = 1`, `T²` times it
at `g = 0`, `T⁻²` times it at `g = 2`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-23).
Catalogue: qt-def-genus-g-free-energy-of-the-two-matrix-model. -/
def genusFreeEnergy (g : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => m.freeEnergyGenusCoeff k g

end TwoMatrixModel

end RandomMatrix

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The simple branch points of `f : X → ℂ`, indexed by `J`, with the behaviour at them of a
second function `g : X → ℂ`: distinct points that are exactly the zeros of `df` where `f` is
holomorphic, each with a square-root chart `f = f(b_j) + z̃_j²`, at each of which `g` is
holomorphic in the coordinate `z̃_j` with non-zero derivative. For `f = y`, `g = x` these are
the points `b_j` of Appendix C, with `x'(b_j) ≠ 0`.

The points `b_j` are introduced in the source on p. 79, after (C-2).

The two conditions on `g` (`analyticAt_branchPoint`, `deriv_branchPoint_ne_zero`) are not
stated on p. 79 or in Appendix C. They are the exchange of `x` and `y` applied to the
requirement that p. 11 puts on a curve at its branch points, in the reading of
`SpectralCurve` (its fields `analyticAt_y_branchPoint`, `deriv_y_branchPoint_ne_zero`: `y` is
analytic in the coordinate `z_i` at `a_i`, with non-zero derivative there). The exchange of `x`
and `y` is the one named on p. 79. The printed formulas rely on the two conditions just as
`F^{(1)}` and the recursion rely on those of p. 11: (C-2) takes the logarithm of `x'(b_j)`, and
(C-1) divides by `x(q) − x(q̃)`, which in the coordinate `z̃_j` is `2 x'(b_j) z̃_j + O(z̃_j³)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Appendix C.1,
p. 79, Eq. (C-1)–(C-2) and the prose after them; §3, p. 11 (with `x` and `y` exchanged).
Catalogue: qt-con-x-y-exchanged-genus-one-free-energy. -/
structure SimpleBranchPoints (f g : X → ℂ) (J : Type*) where
  /-- The branch points `b_j`. -/ point : J → X
  /-- They are distinct. -/ point_injective : Function.Injective point
  /-- They are the zeros of `df`. -/ mem_range_point : ∀ p, p ∈ Set.range point ↔
    AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      deriv (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = 0
  /-- The square-root chart `z̃_j = √(f - f(b_j))`. -/ chart : ∀ j, SimpleBranchChart f (point j)
  /-- `g` is holomorphic at `b_j`, in the coordinate `z̃_j`. -/
  analyticAt_branchPoint : ∀ j, AnalyticAt ℂ (g ∘ (chart j).chart.symm) 0
  /-- `g'(b_j) = dg/dz̃_j (b_j) ≠ 0`: `g` behaves like a square root of `f - f(b_j)`. -/
  deriv_branchPoint_ne_zero : ∀ j, deriv (g ∘ (chart j).chart.symm) 0 ≠ 0

namespace SpectralCurve

variable [IsManifold 𝓘(ℂ) ω X] {ι : Type*} [Fintype ι] (S : SpectralCurve X ι)
  {J : Type*} [Fintype J]

/-- The `x ↔ y` image of `F^{(1)}`: `F̂^{(1)} = -½ ln τ_B^y - (1/24) ln Π_j x'(b_j)`, over the
branch points `b_j` of `y`, with `x'(b_j) = dx/dz̃_j (b_j)` in the square-root chart of `y`; the
Bergman τ-function `τBy` of the `y`-projection is an argument (defined only up to a constant).
The data `b` carry `x'(b_j) ≠ 0` for every `j` (`SimpleBranchPoints.deriv_branchPoint_ne_zero`),
so the logarithm is of a non-zero product.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (C-2).
Catalogue: qt-con-x-y-exchanged-genus-one-free-energy. -/
def exchangedFreeEnergyOne (b : SimpleBranchPoints S.y S.x J) (τBy : ℂ) : ℂ :=
  -(1 / 2) * log τBy - (1 / 24) * log (∏ j, deriv (S.x ∘ (b.chart j).chart.symm) 0)

/-- The `x ↔ y` image of `W_1^{(1)}`, against `dx(p)`:
`Ŵ_1^{(1)}(p) = -Σ_j Res_{q→b_j} (∫_{q̃}^{q} B(p,ξ)) / (2 (x(q) - x(q̃)) dy(q)) · B(q, q̃)`.
In `q = z̃_j⁻¹(z)`, with `X = x ∘ z̃_j⁻¹`: `dy(q) = 2z dz`, the path `ξ = z̃_j⁻¹(s z)`, `s` from
`-1` to `1`, gives `∫_{q̃}^{q} B(p,ξ) = z ∫_{-1}^{1} B(p,ξ) X'(s z) ds`, and
`B(q, q̃) = B(q, q̃) X'(z) (-X'(-z)) dz²`.
The data `b` carry `X` analytic at `0` with `X'(0) ≠ 0`
(`SimpleBranchPoints.analyticAt_branchPoint`, `deriv_branchPoint_ne_zero`): the divisor
`x(q) − x(q̃) = X(z) − X(−z)` is `2 X'(0) z + O(z³)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (C-1).
Catalogue: qt-con-x-y-exchanged-genus-one-one-point-function. -/
def exchangedOnePointOne (b : SimpleBranchPoints S.y S.x J) (p : X) : ℂ :=
  -∑ j, residue (fun z =>
    z * (∫ s in (-1 : ℝ)..1, S.bergman p ((b.chart j).chart.symm (s * z)) *
        deriv (S.x ∘ (b.chart j).chart.symm) (s * z)) /
      (2 * (S.x ((b.chart j).chart.symm z) - S.x ((b.chart j).chart.symm (-z))) * (2 * z)) *
      (S.bergman ((b.chart j).chart.symm z) ((b.chart j).chart.symm (-z)) *
        (deriv (S.x ∘ (b.chart j).chart.symm) z * -deriv (S.x ∘ (b.chart j).chart.symm) (-z)))) 0

end SpectralCurve

end TopologicalRecursion
