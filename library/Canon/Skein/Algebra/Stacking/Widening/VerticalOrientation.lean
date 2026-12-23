import Canon.Skein.Algebra.Stacking

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace StackingSurjective

/-- Where the extended charts at `x` and at `y` coincide, the derivative at `y` of the extended
chart at `x` is the identity of the model vector space (corners and boundary allowed). -/
theorem mfderiv_extChartAt_of_eq_corners {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {x y : M} (h : extChartAt I x = extChartAt I y) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) y = ContinuousLinearMap.id ℝ E := by
  have hy : y ∈ (chartAt H x).source := by
    have hmem : y ∈ (extChartAt I y).source := mem_extChartAt_source y
    rw [← h, extChartAt_source] at hmem
    exact hmem
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) y := mdifferentiableAt_extChartAt hy
  rw [hd.mfderiv]
  have hev : writtenInExtChartAt I 𝓘(ℝ, E) y (extChartAt I x) =ᶠ[𝓝[range I] (extChartAt I y y)]
      id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq]
    rw [h]
    exact (extChartAt I y).right_inv hz
  have hz : writtenInExtChartAt I 𝓘(ℝ, E) y (extChartAt I x) (extChartAt I y y) =
      id (extChartAt I y y) := hev.self_of_nhdsWithin (mem_range_self _)
  have hmem : extChartAt I y y ∈ range I := mem_range_self _
  exact ((hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev hz).fderivWithin
    (I.uniqueDiffOn _ hmem)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IF : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold IF ∞ F]
  [Fact (Module.finrank ℝ E = 2)]

/-- The orientation of the open thickening `F × (-1,1)` read at `(x, s)` does not depend on the
height `s`. -/
theorem orientation_vertical (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (x : F)
    (s s' : 𝕀) : o.toFun (x, s) = o.toFun (x, s') := by
  have hne : Nonempty (Fin (Module.finrank ℝ (E × ℝ))) :=
    ⟨⟨0, by rw [(Fact.out : Module.finrank ℝ (E × ℝ) = 3)]; norm_num⟩⟩
  have hcard : Fintype.card (Fin (Module.finrank ℝ (E × ℝ))) = Module.finrank ℝ (E × ℝ) :=
    Fintype.card_fin _
  have hloc : IsLocallyConstant fun t : 𝕀 => o.toFun (x, t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have h := ((continuous_const.prodMk continuous_id).tendsto t).eventually
      (o.eventually_det_pos (x, t))
    filter_upwards [h] with t' ht'
    simp only [id_eq] at ht'
    have hch : extChartAt (IF.prod 𝓘(ℝ, ℝ)) (x, t) = extChartAt (IF.prod 𝓘(ℝ, ℝ)) (x, t') := rfl
    have key := ht' ((o.toFun (x, t)).someBasis hcard) ((o.toFun (x, t')).someBasis hcard)
      (Orientation.someBasis_orientation _ _) (Orientation.someBasis_orientation _ _)
    rw [mfderiv_extChartAt_of_eq_corners hch] at key
    have ho := (((o.toFun (x, t)).someBasis hcard).orientation_eq_iff_det_pos
      ((o.toFun (x, t')).someBasis hcard)).2 key
    rw [Orientation.someBasis_orientation, Orientation.someBasis_orientation] at ho
    exact ho.symm
  have : PreconnectedSpace 𝕀 := Subtype.preconnectedSpace isPreconnected_Ioo
  exact hloc.apply_eq_of_preconnectedSpace s s'

end StackingSurjective
