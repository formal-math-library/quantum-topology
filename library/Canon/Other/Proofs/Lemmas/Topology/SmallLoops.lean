import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Small loops in a manifold

In an open subset of a space with charts in a normed space every point has a neighbourhood whose
loops are null-homotopic in the subset.

## Main results

* `Canon.exists_nhds_loops_nullhomotopic`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

/-- A point of an open subset of a manifold has a neighbourhood in which every loop is
null-homotopic in the subset. -/
theorem exists_nhds_loops_nullhomotopic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {U : Set X} (hU : IsOpen U) (x : U) :
    ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a), (∀ t, l t ∈ V) → l.Homotopic (Path.refl a) := by
  let φ := chartAt E (x : X)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((φ.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨φ.map_source (mem_chart_source E (x : X)), show φ.symm (φ x) ∈ U by
        rw [φ.left_inv (mem_chart_source E (x : X))]; exact x.2⟩)
  have hinv : ∀ q : Metric.ball (φ x) ε, φ.symm q ∈ U := fun q => (hball q.2).2
  let f : C(Metric.ball (φ x) ε, U) := ⟨fun q => ⟨φ.symm q, hinv q⟩,
    ((φ.continuousOn_symm.mono fun q hq => (hball hq).1).domRestrict).subtype_mk _⟩
  refine ⟨Subtype.val ⁻¹' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε),
    (φ.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val |>.mem_nhds
      ⟨mem_chart_source E (x : X), Metric.mem_ball_self hε⟩, fun a l hl => ?_⟩
  have : ContractibleSpace (Metric.ball (φ x) ε) :=
    (convex_ball _ ε).contractibleSpace ⟨_, Metric.mem_ball_self hε⟩
  let y : Metric.ball (φ x) ε := ⟨φ a, by simpa using (hl 0).2⟩
  let L : Path y y :=
    { toFun := fun t => ⟨φ (l t), (hl t).2⟩
      continuous_toFun := (φ.continuousOn.comp_continuous
        (continuous_subtype_val.comp l.continuous) fun t => (hl t).1).subtype_mk _
      source' := Subtype.ext (by simp [y])
      target' := Subtype.ext (by simp [y]) }
  have hy : f y = a := Subtype.ext (φ.left_inv (by simpa using (hl 0).1))
  have h := ((SimplyConnectedSpace.paths_homotopic L (Path.refl y)).map f).pathCast hy.symm hy.symm
  convert h using 1
  · exact Path.ext (funext fun t => Subtype.ext (φ.left_inv (hl t).1).symm)
  · exact Path.ext (funext fun t => hy.symm)

end Canon

end
