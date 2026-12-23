/-
Orthonormal frames of metrics that are stretched along a neck.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Stretching the neck of a Riemannian manifold

Let a Riemannian manifold be cut along a hypersurface `Y`, and let its metric be `dr² + g_Y` on a
collar of `Y`, where `r ∈ [-1, 1]` is the signed distance from `Y`.  The neck is stretched when the
metric is replaced on the collar by `f_s(r) dr² + g_Y`, for a family of functions `f_s` that grow
near `r = 0`.  For `s → ∞` the collar breaks up into two cylindrical ends.

When the metric is given by an orthonormal frame that contains the normal field `∂/∂r` of the
collar, this field is divided by the square root of `f_s(r)`.

## Main definitions

* `Published3.Manifold.neckFactor s`: the function `f_s`.
* `Published3.Manifold.stretchedFrame e j U r s`: the orthonormal frame of the stretched metric.
-/

open scoped ENNReal Manifold

noncomputable section

namespace Published3.Manifold

/-- The **function `f_s`** by which the metric of a collar is stretched, for `s ∈ [0, ∞]`.  It
smooths out the function with the value `(1 + s⁻²) / (r² + s⁻²)` for `|r| ≤ 1` and the value `1`
elsewhere, which is `1` for `s = 0` and `r⁻²` on the neck for `s = ∞`.  The two agree for
`|r| ≤ 1/2` and for `|r| ≥ 1`.

See more: kronheimer-mrowka-unknot-detector p.44
Convention: the source does not say how the function is smoothed near `r = ±1`; here its two formulas are interpolated for `1/2 ≤ |r| ≤ 1`. For `s = ∞` the value at `r = 0`, where the metric is broken, is `0`. -/
def neckFactor (s : ℝ≥0∞) (r : ℝ) : ℝ :=
  1 + Real.smoothTransition (2 * (1 - |r|)) *
    ((if s = 0 then 1 else (1 + s⁻¹.toReal ^ 2) / (r ^ 2 + s⁻¹.toReal ^ 2)) - 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Classical in
/-- The orthonormal frame of a metric that is **stretched along a neck**.  Let `e` be an orthonormal
frame of a Riemannian manifold `M`, and let `U` be a collar of a hypersurface `Y` on which the
metric is `dr² + g_Y`, with the signed distance `r` from `Y`, and on which `e j` is the normal field
`∂/∂r`.  The new frame is `f_s(r)^(-1/2) e j` and the fields `e i` for `i ≠ j` on `U`, and `e`
elsewhere.  It is orthonormal for the metric that is `f_s(r) dr² + g_Y` on `U` and the old one
elsewhere.

See more: kronheimer-mrowka-unknot-detector p.44
Convention: metrics are given by orthonormal frames, and one collar is stretched at a time. The definition takes any fields `e`, set `U` and function `r`. For `s = ∞` the metric is broken along `Y`, where the field is `0`. -/
def stretchedFrame {ι : Type*} [DecidableEq ι] (e : ι → (x : M) → TangentSpace I x) (j : ι)
    (U : Set M) (r : M → ℝ) (s : ℝ≥0∞) : ι → (x : M) → TangentSpace I x :=
  Function.update e j fun x =>
    if x ∈ U then (√(neckFactor s (r x)))⁻¹ • e j x else e j x

end Published3.Manifold
