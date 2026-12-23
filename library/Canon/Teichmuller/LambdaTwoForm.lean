/-
The two-form of an ideal triangulation in the logarithms of edge coordinates.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.Data.Real.Basic

/-!
# The exchange two-form of an ideal triangulation

An ideal triangulation gives, on positive coordinates attached to its edges, the closed two-form
whose coefficients in the logarithms of the coordinates are half the entries of the skew-adjacency
matrix.  In lambda lengths this form is, up to a universal constant, the pull-back of the
Weil–Petersson form to decorated Teichmüller space.

## Main definitions

* `Teichmuller.lambdaTwoForm T y v w`: the value of the form at `y` on the vectors `v` and `w`.
-/

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

/-- The two-form `(1/2) ∑ b_ef d log y_e ∧ d log y_f` of an ideal triangulation `T`, with
`b` its skew-adjacency matrix, at the point `y` of `E → ℝ` on the vectors `v` and `w`.

See more: gsv-cluster-algebras-weil p.12
Convention: `(α ∧ β)(v, w) = α v * β w - α w * β v`; of an edge `e`'s four neighbours in its two triangles `e₁` and `e₃` precede `e` counterclockwise and enter with `+`, half the sum over ordered pairs of edges; self-folded triangles are allowed; meant for positive `y`, a zero coordinate giving zero terms. -/
noncomputable def lambdaTwoForm (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) : ℝ :=
  1 / 2 * ∑ e, ∑ f, (T.skewAdjacency e f : ℝ) *
    (v e / y e * (w f / y f) - w e / y e * (v f / y f))

end Teichmuller
