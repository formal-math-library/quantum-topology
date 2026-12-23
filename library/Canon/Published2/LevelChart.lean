/-
Charts of a manifold adapted to a level set of a function, and the charts of the level set.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Charts adapted to a level set

Near a point where the differential of a smooth function does not vanish the function is, up to a
constant, the last coordinate of a chart.  The other coordinates are then a chart of its level set.

## Main definitions

* `Published2.LevelChart.IsLevelChart I φ c e`: the chart `e` is adapted to the level `c` of the
  function `φ`.
* `Published2.LevelChart.levelSetChart h p`: the chart of the level set that such a chart induces.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.LevelChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I) in
/-- The homeomorphism `e` from an open subset of the manifold `M` onto an open subset of `F × ℝ` is
a **chart adapted to the level** `c` of the function `φ : M → ℝ`, a slice chart of the level set: it
is smooth with smooth inverse, and in it the function is `c` plus the last coordinate.  So the
points of the level set `φ = c` in its domain are those whose last coordinate vanishes.

See more: standard textbooks
Convention: the space `F` of the other coordinates is any real normed space, usually `ℝⁿ`; the level set is where the last coordinate is zero. -/
structure IsLevelChart (φ : M → ℝ) (c : ℝ) (e : OpenPartialHomeomorph M (F × ℝ)) : Prop where
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, F × ℝ) ∞ e e.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, F × ℝ) I ∞ e.symm e.target
  /-- The last coordinate is the difference to the level. -/
  apply_eq : ∀ x ∈ e.source, φ x = c + (e x).2

variable {φ : M → ℝ} {c : ℝ} {e : OpenPartialHomeomorph M (F × ℝ)}

/-- In an adapted chart the points of the level set are those with last coordinate zero. -/
theorem IsLevelChart.apply_eq_iff (h : IsLevelChart I φ c e) {x : M} (hx : x ∈ e.source) :
    φ x = c ↔ (e x).2 = 0 := by
  rw [h.apply_eq x hx, add_eq_left]

/-- A point of an adapted chart whose last coordinate is zero lies in the level set. -/
theorem IsLevelChart.symm_mem (h : IsLevelChart I φ c e) {y : F} (hy : (y, (0 : ℝ)) ∈ e.target) :
    e.symm (y, 0) ∈ φ ⁻¹' {c} :=
  (h.apply_eq_iff (e.map_target hy)).2 (by rw [e.right_inv hy])

open Classical in
/-- The **chart of the level set** `φ = c` induced by a chart `e` adapted to this level: the points
of the level set in the domain of `e` are sent to their coordinates other than the last one, which
is zero.  A vector `y` comes from the point with the coordinates `(y, 0)`.

See more: standard textbooks
Convention: off the domain of the inverse, which consists of the `y` for which `(y, 0)` are coordinates of a point, the inverse takes the value `p`. -/
def levelSetChart (h : IsLevelChart I φ c e) (p : φ ⁻¹' {c}) :
    OpenPartialHomeomorph (φ ⁻¹' {c}) F where
  toFun x := (e x).1
  invFun y := if hy : (y, (0 : ℝ)) ∈ e.target then ⟨e.symm (y, 0), h.symm_mem hy⟩ else p
  source := {x | (x : M) ∈ e.source}
  target := {y | (y, (0 : ℝ)) ∈ e.target}
  map_source' x hx := by
    have h0 : ((e x).1, (0 : ℝ)) = e x := Prod.ext rfl ((h.apply_eq_iff hx).1 x.2).symm
    exact h0 ▸ e.map_source hx
  map_target' y (hy : (y, (0 : ℝ)) ∈ e.target) := by
    rw [dif_pos hy]
    exact e.map_target hy
  left_inv' x hx := by
    have h0 : ((e x).1, (0 : ℝ)) = e x := Prod.ext rfl ((h.apply_eq_iff hx).1 x.2).symm
    rw [dif_pos (h0 ▸ e.map_source hx)]
    exact Subtype.ext ((congrArg e.symm h0).trans (e.left_inv hx))
  right_inv' y (hy : (y, (0 : ℝ)) ∈ e.target) := by
    rw [dif_pos hy]
    exact congrArg Prod.fst (e.right_inv hy)
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((e.continuousOn_symm.comp
      (f := fun y : F => (y, (0 : ℝ))) (by fun_prop) fun y hy => hy).congr fun y hy => ?_)
    exact congrArg Subtype.val (dif_pos hy)

end Published2.LevelChart
