import Canon.Probability.RandomMatrix.ExternalField.SpectralCurve
import Canon.Probability.RandomMatrix.TwoMatrixModel.FreeEnergy

noncomputable section

open Complex Filter Topology Manifold
open scoped ContDiff

namespace RandomMatrix

/-- The coefficient `f^{(h)}` of `N^{-2h}` in the large-`N` expansion `f(N) = Σ_h N^{-2h} f^{(h)}`,
read off in turn by limits: it is the genus-`h` coefficient of `N² f(N) = Σ_h N^{2-2h} f^{(h)}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-17)-(D-19), unnumbered.
Catalogue: qt-def-meromorphic-forms-w-k-and-u-k-on-the-spectral-curve-of-the-m. -/
def largeNCoeff (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  genusExpansionCoeff (fun N => (N : ℂ)) (fun N => (N : ℂ) ^ 2 * f N) h

namespace ExternalFieldModel.SpectralCurve

variable {ms : ∀ n, ExternalFieldModel n} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (C : SpectralCurve ms X)

/-- The physical sheet of `Σ`: the points `p` where `x` is holomorphic and, at every point `q`
near `p` with `x(q)` not real and `y` holomorphic at `q`, `Y_N(x(q)) = V'(x(q)) - w̄_1(x(q))` of
the size-`N` model tends to `y(q)` as `N → ∞`. At real `x` the finite-`N` value `Y_N(x)` is the
junk `V'(x)`; the poles of `y` over finite `x` (over the poles of `V'`) are not excluded.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-16), unnumbered.
Catalogue: qt-con-the-sheet-points-p-i-on-the-spectral-curve-of-the-matrix-mod. -/
def physicalSheet : Set X :=
  {p | AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
    ∀ᶠ q in 𝓝 p, (C.x q).im ≠ 0 →
      AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) →
        Tendsto (fun N => (ms N).spectralY (C.x q)) atTop (𝓝 (C.y q))}

/-- The sheet points `p^0, …, p^s` of `Σ` over `x(p)`, for a finite point `p`: the
`s + 1 = deg_y E^{(0)}` distinct finite points with `x(p^i) = x(p)`, all of them, with `p` among
them and `p^0` in the physical sheet.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-16), unnumbered.
Catalogue: qt-con-the-sheet-points-p-i-on-the-spectral-curve-of-the-matrix-mod. -/
structure SheetPoints (s : ℕ) (p : X) where
  /-- The point `p^i`. -/
  point : Fin (s + 1) → X
  /-- There are `deg_y E^{(0)}` sheet points, one on each sheet of `x`. -/
  card_eq : s + 1 = MvPolynomial.degreeOf 1 C.E₀
  /-- `p` is one of its own sheet points (so `p` is a finite point of `x`). -/
  exists_point_eq : ∃ i, point i = p
  /-- The `p^i` are distinct. -/
  injective : Function.Injective point
  /-- Each `p^i` is a finite point of `x`. -/
  analyticAt_point : ∀ i, AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) (point i)).symm)
    (extChartAt 𝓘(ℂ) (point i) (point i))
  /-- `x(p^i) = x(p)`. -/
  x_point : ∀ i, C.x (point i) = C.x p
  /-- Every finite point `q` with `x(q) = x(p)` is some `p^i`. -/
  mem_range : ∀ q, AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) →
    C.x q = C.x p → q ∈ Set.range point
  /-- `p^0` lies in the physical sheet. -/
  point_zero_mem : point 0 ∈ C.physicalSheet

/-- `W_k(p_K) = w̄_k(x(p_1), …, x(p_k)) dx(p_1) ⋯ dx(p_k)` for the model of size `N`, at points
of the physical sheet with `x` not real (at real `x` the finite-`N` correlator is junk), as its
coefficient against `dx(p_1) ⋯ dx(p_k)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-17)-(D-19), unnumbered.
Catalogue: qt-def-meromorphic-forms-w-k-and-u-k-on-the-spectral-curve-of-the-m. -/
def correlationForm (k N : ℕ)
    (p : Fin k → {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) : ℂ :=
  (ms N).renormalizedCorrelator k fun j => C.x (p j)

/-- `W_k^{(h)}`, the coefficient of `N^{-2h}` in `W_k = Σ_h N^{-2h} W_k^{(h)}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-17)-(D-19), unnumbered.
Catalogue: qt-def-meromorphic-forms-w-k-and-u-k-on-the-spectral-curve-of-the-m. -/
def correlationFormCoeff (k h : ℕ)
    (p : Fin k → {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) : ℂ :=
  largeNCoeff (fun N => C.correlationForm k N p) h

/-- `U_k(p, y; p_K) = ū_k(x(p), y; x(p_1), …, x(p_k)) dx(p) dx(p_1) ⋯ dx(p_k)` for the model of
size `N`, at points of the physical sheet with `x` not real (at real `x` the finite-`N` function
is junk), as its coefficient against `dx(p) dx(p_1) ⋯ dx(p_k)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-17)-(D-19), unnumbered.
Catalogue: qt-def-meromorphic-forms-w-k-and-u-k-on-the-spectral-curve-of-the-m. -/
def auxForm (k N : ℕ) (p : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (y : ℂ)
    (pK : Fin k → {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) : ℂ :=
  (ms N).renormalizedAuxU k (C.x p) y fun j => C.x (pK j)

/-- `U_k^{(h)}`, the coefficient of `N^{-2h}` in `U_k = Σ_h N^{-2h} U_k^{(h)}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.2,
Eq. (D-17)-(D-19), unnumbered.
Catalogue: qt-def-meromorphic-forms-w-k-and-u-k-on-the-spectral-curve-of-the-m. -/
def auxFormCoeff (k h : ℕ) (p : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (y : ℂ)
    (pK : Fin k → {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) : ℂ :=
  largeNCoeff (fun N => C.auxForm k N p y pK) h

end ExternalFieldModel.SpectralCurve

end RandomMatrix
