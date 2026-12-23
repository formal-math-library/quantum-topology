import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open Set Filter Topology
open scoped Manifold ContDiff

namespace ManifoldOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Where the extended charts at `x` and at `y` coincide, the derivative at `y` of the extended
chart at `x` is the identity of the model vector space `E` (the chart read in itself).
Standing hypotheses: the model has no boundary (`I.Boundaryless`), `M` is a `C¹` manifold.
See more: none (infrastructure: the chain rule for a chart read in itself).
Catalogue: infrastructure. -/
theorem mfderiv_extChartAt_of_eq [I.Boundaryless] [IsManifold I 1 M] {x y : M}
    (h : extChartAt I x = extChartAt I y) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) y = ContinuousLinearMap.id ℝ E := by
  have hy : y ∈ (chartAt H x).source := by
    have hmem : y ∈ (extChartAt I y).source := mem_extChartAt_source y
    rw [← h, extChartAt_source] at hmem
    exact hmem
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) y := mdifferentiableAt_extChartAt hy
  rw [hd.mfderiv]
  have hev : writtenInExtChartAt I 𝓘(ℝ, E) y (extChartAt I x) =ᶠ[𝓝 (extChartAt I y y)] id := by
    filter_upwards [extChartAt_target_mem_nhds y] with z hz
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq]
    rw [h]
    exact (extChartAt I y).right_inv hz
  rw [I.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, fderiv_id]

variable [FiniteDimensional ℝ E]

/-- The orientation of a manifold covered by one chart that is constant in that chart: `M` is a
`C¹` manifold without boundary all of whose extended charts coincide
(`∀ x y, extChartAt I x = extChartAt I y`), `w` is an orientation of the model vector space `E`,
and the orientation of `T_x M = E` is `w` at every `x`. The continuity clause of
`ManifoldOrientation` holds because the chart read in itself has derivative the identity
(`mfderiv_extChartAt_of_eq`).
Used for: the open interval `(a, b) ⊆ ℝ`, open subsets of `ℂ` (the twice-punctured disk), and
their products (open thickenings), each of which has one chart, the inclusion.
Not claimed: manifolds needing more than one chart (the circle, the torus, closed surfaces); a
manifold with boundary (the closed interval).
See more: none
Catalogue: infrastructure. -/
def ofSingleChart [I.Boundaryless] [IsManifold I 1 M]
    (h : ∀ x y : M, extChartAt I x = extChartAt I y)
    (w : Orientation ℝ E (Fin (Module.finrank ℝ E))) : ManifoldOrientation I M where
  toFun _ := w
  eventually_det_pos x := Eventually.of_forall fun y b b' hb hb' ↦ by
    rw [mfderiv_extChartAt_of_eq (h x y)]
    exact (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)

end ManifoldOrientation
