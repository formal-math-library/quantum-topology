import Canon.Topology.ManifoldGraph.Basic

noncomputable section

open Set
open scoped Manifold ContDiff

namespace ManifoldOrientation

open Filter Topology TopologicalSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

theorem mfderiv_extChartAt_opens (U : Opens M) (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v =
      mfderiv I 𝓘(ℝ, E) (extChartAt I (x : M)) y v := by
  have hs : ∀ᶠ y : U in 𝓝 x, (y : M) ∈ (chartAt H (x : M)).source :=
    (continuous_subtype_val.tendsto x).eventually
      ((chartAt H (x : M)).open_source.mem_nhds (mem_chart_source H (x : M)))
  filter_upwards [hs] with y hy v
  have hyU : y ∈ (chartAt H x).source := by
    show y ∈ ((chartAt H (x : M)).subtypeRestr ⟨x⟩).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hy
  rw [(mdifferentiableAt_extChartAt hyU).mfderiv, (mdifferentiableAt_extChartAt hy).mfderiv]
  set e := chartAt H (y : M)
  have ht : (e.subtypeRestr ⟨y⟩).target ∈ 𝓝 (e y) :=
    (e.subtypeRestr ⟨y⟩).open_target.mem_nhds (e.map_subtype_source ⟨y⟩ (mem_chart_source H _))
  have heq : e.symm =ᶠ[𝓝 (e y)] Subtype.val ∘ (e.subtypeRestr ⟨y⟩).symm :=
    Filter.eventuallyEq_of_mem ht (e.subtypeRestr_symm_eqOn ⟨y⟩)
  have hI : Tendsto I.symm (𝓝 (I (e y))) (𝓝 (e y)) := by
    simpa using I.continuous_symm.tendsto (I (e y))
  have key : writtenInExtChartAt I 𝓘(ℝ, E) y (extChartAt I x) =ᶠ[𝓝 (I (e y))]
      writtenInExtChartAt I 𝓘(ℝ, E) (y : M) (extChartAt I (x : M)) := by
    filter_upwards [hI.eventually heq] with z hz
    have inner : extChartAt I x ((extChartAt I y).symm z) =
        extChartAt I (x : M) ((extChartAt I (y : M)).symm z) := by
      show I (chartAt H (x : M) (((e.subtypeRestr ⟨y⟩).symm (I.symm z)) : M)) =
        I (chartAt H (x : M) (e.symm (I.symm z)))
      rw [hz]
      rfl
    simp only [writtenInExtChartAt, Function.comp_apply, inner]
    rfl
  exact congrArg (fun L : E →L[ℝ] E => L v)
    (Filter.EventuallyEq.fderivWithin_eq (key.filter_mono nhdsWithin_le_nhds) key.self_of_nhds)

variable [FiniteDimensional ℝ E]

def restrictOpens (o : ManifoldOrientation I M) (U : Opens M) : ManifoldOrientation I U where
  toFun y := o.toFun y
  eventually_det_pos x := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (o.eventually_det_pos x),
      mfderiv_extChartAt_opens (I := I) U x] with y hy hc b b' hb hb'
    simp only [hc]
    exact hy b b' hb hb'

end ManifoldOrientation
