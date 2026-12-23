/-
Meridians of a locally flat subset of codimension two.
-/
import Canon.Published2.FlatPair.Chart
import Mathlib.Analysis.Complex.Circle

/-!
# Meridians in a flat chart

In a flat chart with values in `ℂ × H` a subset `D` of codimension two is the axis `{0} × H`.  The
disc `{z | ‖z‖ ≤ r} × {p}` crosses the axis once, at its centre `(0, p)`, and its boundary circle is
a meridian of `D`.

## Main definition

* `Published2.FlatPair.meridian he p hr hp`: the meridian of radius `r` about the point `p` of the
  axis, as a loop in the complement of `D`.
-/

namespace Published2.FlatPair

variable {X H : Type*} [TopologicalSpace X] [TopologicalSpace H] {D : Set X}
  {e : OpenPartialHomeomorph X (ℂ × H)}

/-- A point of a flat chart with non-zero normal coordinate is not in `D`. -/
theorem IsFlatChart.symm_mem_compl (he : IsFlatChart D e) {z : ℂ} {p : H} (hz : z ≠ 0)
    (hp : (z, p) ∈ e.target) : e.symm (z, p) ∈ Dᶜ := fun h =>
  hz ((he.symm_apply_mem_iff hp).1 h).1

/-- The **meridian** of the subset `D` in the flat chart `e` of codimension two: the loop in the
complement of `D` that runs along the boundary of the disc of radius `r > 0` about the point
`(0, p)` of the axis.  In the chart, it sends the point `u` of the unit circle to `(r u, p)`.

See more: izmestiev-joswig-branched-coverings-triangulations p.22
See more: purcell-hyperbolic-knot-theory p.239
Convention: the loop is parametrised by the unit circle and not carried to a base point; it turns counterclockwise in the complex coordinate of the chart. -/
noncomputable def meridian (he : IsFlatChart D e) (p : H) {r : ℝ} (hr : 0 < r)
    (hp : ∀ z : ℂ, ‖z‖ ≤ r → (z, p) ∈ e.target) : C(Circle, ↥Dᶜ) where
  toFun u := ⟨e.symm (r * u, p),
    he.symm_mem_compl (by simpa using hr.ne') (hp _ (by simp [abs_of_pos hr, u.norm_coe]))⟩
  continuous_toFun := (e.continuousOn_symm.comp_continuous (by fun_prop)
    fun u : Circle => hp _ (by simp [abs_of_pos hr, u.norm_coe])).subtype_mk _

end Published2.FlatPair
