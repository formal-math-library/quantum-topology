import Canon.Skein.Graph.Reductive
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.RingQuot
import Mathlib.Topology.Instances.AddCircle.Real


noncomputable section

open Set Topology ArcMarkedSurface Kuperberg LabeledManifoldGraph LabeledManifoldGraph.WithCrossings
open scoped Manifold ContDiff

namespace QT.Witnesses.Skein.Graph.Reductive


section Universal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] (S : ArcMarkedSurface I F)
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (t : Rˣ)

inductive SkeinRel : FreeAlgebra R S.StatedA2Web → FreeAlgebra R S.StatedA2Web → Prop
  | isotopy (W W' : S.StatedA2Web) : W.Isotopic W' →
      SkeinRel (FreeAlgebra.ι R W) (FreeAlgebra.ι R W')
  | kuperberg (B : Finset F)
      (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
      (ε : F → SignType) (σ : F → Fin 3) (h : F → ℝ) (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
      (x : Subtype (IsA2Web (I := I) (B : Set F) ε) →₀ R)
      (hx : x ∈ a2Relations I R (interiorParameter t) o (B : Set F) ε) :
      SkeinRel (x.sum fun D c => c • FreeAlgebra.ι R ⟨B, hB, ε, D, σ, h, hh⟩) 0
  | exchange (b : S.Edge) (φ : ℂ → F) (W W' : S.StatedA2Web) : S.IsPositiveHalfDisc o b φ →
      W.IsEndExchange φ W' → SkeinRel (FreeAlgebra.ι R W) (FreeAlgebra.ι R W')
  | badEnd (b : S.Edge) (φ : ℂ → F) (W W' : S.StatedA2Web) (x : F) : S.IsPositiveHalfDisc o b φ →
      W.IsBadEndSplitting φ W' x → SkeinRel (FreeAlgebra.ι R W)
        ((↑((-1) ^ stateValue (W.state x) * t ^ (8 - 3 * stateValue (W.state x))) : R) •
          FreeAlgebra.ι R W')
  | heightExchange (b : S.Edge) (φ : ℂ → F) (W W₁ W₂ : S.StatedA2Web) :
      S.IsPositiveHalfDisc o b φ → W.IsHeightExchange φ W₁ W₂ → SkeinRel (FreeAlgebra.ι R W)
        ((↑(t ^ (-3 : ℤ)) : R) • FreeAlgebra.ι R W₁ + FreeAlgebra.ι R W₂)
  | fork (b : S.Edge) (φ : ℂ → F) (W : S.StatedA2Web) : S.IsPositiveHalfDisc o b φ →
      W.IsEqualStateFork φ → SkeinRel (FreeAlgebra.ι R W) 0
  | tripod (b : S.Edge) (φ : ℂ → F) (W W' : S.StatedA2Web) : S.IsPositiveHalfDisc o b φ →
      W.IsBoundaryTripod φ W' → SkeinRel (FreeAlgebra.ι R W)
        ((↑(t ^ (-15 : ℤ)) : R) • FreeAlgebra.ι R W')
  | empty (W : S.StatedA2Web) : W.web.1.support = ∅ → SkeinRel (FreeAlgebra.ι R W) 1
  | stack (W W₁ W₂ : S.StatedA2Web) : W.IsStacking W₁ W₂ →
      SkeinRel (FreeAlgebra.ι R W₁ * FreeAlgebra.ι R W₂) (FreeAlgebra.ι R W)

abbrev UniversalAlgebra : Type _ := RingQuot (SkeinRel S o R t)

def universalOf (W : S.StatedA2Web) : UniversalAlgebra S o R t :=
  RingQuot.mkAlgHom R (SkeinRel S o R t) (FreeAlgebra.ι R W)

def universal : SLThreeStatedSkeinAlgebra S o R t (UniversalAlgebra S o R t) where
  of := universalOf S o R t
  isSkeinMap := by
    refine ⟨fun W W' hW => RingQuot.mkAlgHom_rel R (SkeinRel.isotopy W W' hW),
      ⟨?_, fun b φ W W' hφ hW => ?_, fun b φ W W' x hφ hW => ?_,
        fun b φ W W₁ W₂ hφ hW => ?_, fun b φ W hφ hW => ?_, fun b φ W W' hφ hW => ?_⟩,
      fun W hW => ?_, fun W W₁ W₂ hW => ?_⟩
    · intro B hB ε σ h hh x hx
      have := RingQuot.mkAlgHom_rel R (SkeinRel.kuperberg (t := t) (o := o) B hB ε σ h hh x hx)
      rw [map_zero, map_finsuppSum] at this
      simpa only [universalOf, map_smul] using this
    · exact RingQuot.mkAlgHom_rel R (SkeinRel.exchange (R := R) (t := t) b φ W W' hφ hW)
    · simpa only [universalOf, map_smul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.badEnd (R := R) (t := t) b φ W W' x hφ hW)
    · simpa only [universalOf, map_add, map_smul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.heightExchange (R := R) (t := t) b φ W W₁ W₂ hφ hW)
    · simpa only [universalOf, map_zero] using
        RingQuot.mkAlgHom_rel R (SkeinRel.fork (R := R) (t := t) b φ W hφ hW)
    · simpa only [universalOf, map_smul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.tripod (R := R) (t := t) b φ W W' hφ hW)
    · simpa only [universalOf, map_one] using
        RingQuot.mkAlgHom_rel R (SkeinRel.empty (o := o) (t := t) W hW)
    · simpa only [universalOf, map_mul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.stack (o := o) (t := t) W W₁ W₂ hW)
  adjoin_eq_top := by
    rw [show range (universalOf S o R t) =
        RingQuot.mkAlgHom R (SkeinRel S o R t) '' range (FreeAlgebra.ι R) from
      range_comp _ _, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
      AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective R _
  exists_lift B _ _ g hg := by
    refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R g, fun x y r => ?_⟩, fun W => ?_⟩
    · induction r with
      | isotopy W W' hW => simpa using hg.1 W W' hW
      | kuperberg B' hB ε σ h hh x hx =>
        simpa [map_finsuppSum] using hg.2.1.1 B' hB ε σ h hh x hx
      | exchange b φ W W' hφ hW => simpa using hg.2.1.2.1 b φ W W' hφ hW
      | badEnd b φ W W' x hφ hW => simpa using hg.2.1.2.2.1 b φ W W' x hφ hW
      | heightExchange b φ W W₁ W₂ hφ hW => simpa using hg.2.1.2.2.2.1 b φ W W₁ W₂ hφ hW
      | fork b φ W hφ hW => simpa using hg.2.1.2.2.2.2.1 b φ W hφ hW
      | tripod b φ W W' hφ hW => simpa using hg.2.1.2.2.2.2.2 b φ W W' hφ hW
      | empty W hW => simpa using hg.2.2.1 W hW
      | stack W W₁ W₂ hW => simpa using hg.2.2.2 W W₁ W₂ hW
    · simp [universalOf]

end Universal


noncomputable def torusWindow (b : Bool) : ℝ := if b then 1 / 2 else 1

theorem half_le_torusWindow (b : Bool) : 1 / 2 ≤ torusWindow b := by
  cases b <;> norm_num [torusWindow]

abbrev FlatTorus : Type := UnitAddCircle × UnitAddCircle

noncomputable def halfPlaneChart : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![max p.1 0, p.2], by simp⟩
  invFun x := (x.1 0, x.1 1)
  source := {p | 0 < p.1}
  target := {x | 0 < x.1 0}
  map_source' p hp := by simpa using hp
  map_target' x hx := hx
  left_inv' p hp := by
    have : (0 : ℝ) < p.1 := hp
    simp [max_eq_left this.le]
  right_inv' x hx := by
    have h0 : (0 : ℝ) < x.1 0 := hx
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [max_eq_left h0.le]
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.max continuous_const
      · exact continuous_snd)
  continuousOn_invFun := Continuous.continuousOn
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))

noncomputable def torusChart (c : Bool × Bool) :
    OpenPartialHomeomorph FlatTorus (EuclideanHalfSpace 2) :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.1)).symm.prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.2)).symm).trans halfPlaneChart

noncomputable def torusPick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

theorem ne_torusWindow_torusPick (t : UnitAddCircle) :
    t ≠ ((torusWindow (torusPick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : torusPick t = true := by simp [torusPick, h]
    rw [hp, h, torusWindow, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : torusPick t = false := by simp [torusPick, h]
    rw [hp, torusWindow, if_neg Bool.false_ne_true]
    exact h

theorem mem_torusChart_source {c : Bool × Bool} {q : FlatTorus}
    (h1 : q.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle))
    (h2 : q.2 ≠ ((torusWindow c.2 : ℝ) : UnitAddCircle)) : q ∈ (torusChart c).source := by
  simp only [torusChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
    OpenPartialHomeomorph.symm_source, AddCircle.openPartialHomeomorphCoe_target]
  refine ⟨⟨h1, h2⟩, ?_⟩
  show 0 < (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.1)).symm q.1
  have := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.1)).map_target
    (x := q.1) h1
  exact lt_trans (by linarith [half_le_torusWindow c.1]) this.1

noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) FlatTorus where
  atlas := Set.range torusChart
  chartAt q := torusChart (torusPick q.1, torusPick q.2)
  mem_chart_source _ := mem_torusChart_source (ne_torusWindow_torusPick _)
    (ne_torusWindow_torusPick _)
  chart_mem_atlas _ := ⟨_, rfl⟩


theorem circle_symm_coe (a u : ℝ) :
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm (u : UnitAddCircle) =
      toIcoMod one_pos a u := rfl

theorem torusChart_transition_eventuallyEq (i j : Bool × Bool) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝓡∂ 2).symm ⁻¹' ((torusChart i).symm ≫ₕ torusChart j).source ∩ range (𝓡∂ 2)) :
    ∃ c, ((𝓡∂ 2) ∘ ((torusChart i).symm ≫ₕ torusChart j) ∘ (𝓡∂ 2).symm) =ᶠ[𝓝 x]
      fun y => y + c := by
  obtain ⟨⟨hxt, hxs⟩, -⟩ := hx
  have hx0 : 0 < x 0 := by
    have h : 0 < max (x 0) 0 := hxt.1
    exact (lt_max_iff.1 h).resolve_right (lt_irrefl 0)
  have h1 : ((max (x 0) 0 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.1 : ℝ) : UnitAddCircle) :=
    hxs.1.1
  have h2 : ((x 1 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.2 : ℝ) : UnitAddCircle) := hxs.1.2
  rw [max_eq_left hx0.le] at h1
  have e0 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h1)
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.2)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x
  have c1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 1) (𝓝 x) (𝓝 (x 1)) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto x
  refine ⟨WithLp.toLp 2 ![-(toIcoDiv one_pos (torusWindow j.1) (x 0) : ℝ),
    -(toIcoDiv one_pos (torusWindow j.2) (x 1) : ℝ)], ?_⟩
  filter_upwards [c0.eventually e0, c1.eventually e1, c0.eventually (lt_mem_nhds hx0)]
    with y hy0 hy1 hpos
  change (WithLp.toLp 2 ![max (toIcoMod one_pos (torusWindow j.1) (max (y 0) 0)) 0,
    toIcoMod one_pos (torusWindow j.2) (y 1)] : EuclideanSpace ℝ (Fin 2)) = _
  have hm : 0 ≤ toIcoMod one_pos (torusWindow j.1) (y 0) :=
    le_trans (by linarith [half_le_torusWindow j.1]) (left_le_toIcoMod _ _ _)
  rw [max_eq_left hpos.le, max_eq_left hm, ← self_sub_toIcoDiv_zsmul,
    ← self_sub_toIcoDiv_zsmul, hy0, hy1]
  ext k
  fin_cases k <;> simp [sub_eq_add_neg]


instance : IsManifold (𝓡∂ 2) ∞ FlatTorus :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := torusChart_transition_eventuallyEq i j hx
    exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

theorem tangentCoordChange_flatTorus {x y z : FlatTorus}
    (hx : z ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy : z ∈ (chartAt (EuclideanHalfSpace 2) y).source) :
    tangentCoordChange (𝓡∂ 2) x y z = ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡∂ 2) x z ∈ (𝓡∂ 2).symm ⁻¹'
      ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ chartAt (EuclideanHalfSpace 2) y).source ∩
        range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨c, hc⟩ := torusChart_transition_eventuallyEq (torusPick x.1, torusPick x.2)
    (torusPick y.1, torusPick y.2) hp
  rw [tangentCoordChange_def]
  exact (((hasFDerivAt_id _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    (hc.filter_mono nhdsWithin_le_nhds) hc.eq_of_nhds).fderivWithin
    ((𝓡∂ 2).uniqueDiffOn _ hp.2)

theorem mfderiv_extChartAt_flatTorus {x y : FlatTorus}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) y =
      ContinuousLinearMap.id ℝ _ := by
  rw [(mdifferentiableAt_extChartAt hy).mfderiv]
  have h := tangentCoordChange_flatTorus (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  exact h

noncomputable def flatTorusOrientation : ManifoldOrientation (𝓡∂ 2) FlatTorus where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy b b' hb hb'
    rw [mfderiv_extChartAt_flatTorus hy]
    exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

theorem boundary_flatTorus : (𝓡∂ 2).boundary FlatTorus = ∅ := by
  rw [← ModelWithCorners.compl_interior, Set.compl_empty_iff]
  refine eq_univ_of_forall fun q => ?_
  show extChartAt (𝓡∂ 2) q q ∈ interior (range (𝓡∂ 2))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  show 0 < max ((AddCircle.openPartialHomeomorphCoe (1 : ℝ)
    (torusWindow (torusPick q.1))).symm q.1) 0
  have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow (torusPick q.1))).map_target
    (x := q.1) (ne_torusWindow_torusPick q.1)
  exact lt_max_of_lt_left (lt_trans (by linarith [half_le_torusWindow (torusPick q.1)]) h.1)


instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

def torusSurface : ArcMarkedSurface (𝓡∂ 2) FlatTorus where
  Edge := Empty
  edge := Empty.elim
  injective p := p.1.elim
  edge_mem a := a.elim
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstance
  t2Space := inferInstance


def meridian (s : ℝ) : FlatTorus := ((s : UnitAddCircle), ((0 : ℝ) : UnitAddCircle))

def unitX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem meridian_chart_eventuallyEq (s : ℝ) : ∃ v : EuclideanSpace ℝ (Fin 2),
    (extChartAt (𝓡∂ 2) (meridian s) ∘ meridian) =ᶠ[𝓝 s] fun s' => s' • unitX + v := by
  have h1 := ne_torusWindow_torusPick ((s : ℝ) : UnitAddCircle)
  have e0 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow (torusPick (s : UnitAddCircle)))
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h1)
  refine ⟨WithLp.toLp 2 ![-(toIcoDiv one_pos (torusWindow (torusPick (s : UnitAddCircle))) s : ℝ),
    toIcoMod one_pos (torusWindow (torusPick ((0 : ℝ) : UnitAddCircle))) 0], ?_⟩
  filter_upwards [e0] with y hy
  change (WithLp.toLp 2 ![max (toIcoMod one_pos (torusWindow (torusPick (s : UnitAddCircle))) y) 0,
    toIcoMod one_pos (torusWindow (torusPick ((0 : ℝ) : UnitAddCircle))) 0] :
      EuclideanSpace ℝ (Fin 2)) = _
  have hm : 0 ≤ toIcoMod one_pos (torusWindow (torusPick (s : UnitAddCircle))) y :=
    le_trans (by linarith [half_le_torusWindow (torusPick (s : UnitAddCircle))])
      (left_le_toIcoMod _ _ _)
  rw [max_eq_left hm, ← self_sub_toIcoDiv_zsmul, hy]
  ext k
  fin_cases k <;> simp [unitX, sub_eq_add_neg]

theorem continuous_meridian : Continuous meridian :=
  continuous_quotient_mk'.prodMk continuous_const

theorem contMDiff_meridian : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ meridian := by
  intro s
  rw [contMDiffAt_iff]
  refine ⟨continuous_meridian.continuousAt, ?_⟩
  obtain ⟨v, hv⟩ := meridian_chart_eventuallyEq s
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, id]
  exact (((contDiff_id.smul contDiff_const).add contDiff_const).contDiffAt.congr_of_eventuallyEq
    hv).contDiffWithinAt

theorem mfderiv_meridian_ne_zero (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) meridian s ≠ 0 := by
  obtain ⟨v, hv⟩ := meridian_chart_eventuallyEq s
  have hd := (contMDiff_meridian s).mdifferentiableAt (by simp)
  have hf : HasFDerivAt (fun s' : ℝ => s' • unitX + v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight unitX) s :=
    ((hasFDerivAt_id s).smul_const unitX).add_const v
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id,
    fderivWithin_univ]
  rw [hv.fderiv_eq, hf.fderiv]
  intro h
  have h1 : ((ContinuousLinearMap.id ℝ ℝ).smulRight unitX) (1 : ℝ) = 0 := by rw [h]; rfl
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h1
  simp [unitX] at h2

theorem periodic_meridian : Function.Periodic meridian 1 := fun s =>
  Prod.ext (AddCircle.coe_add_period 1 s) rfl

def meridianWeb : WithCrossings (𝓡∂ 2) FlatTorus (Neg.neg : SignType → SignType) where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 1
  edge := Fin.elim0
  loop _ := meridian
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop _ := contMDiff_meridian
  mfderiv_loop_ne_zero _ := mfderiv_meridian_ne_zero
  periodic_loop _ := periodic_meridian
  edge_end_mem i := i.elim0
  cell_notMem c s _ := by
    rintro (h | h)
    · exact h
    · rw [boundary_flatTorus] at h; exact h
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · exact i.elim0
    rcases c' with i' | j'
    · exact i'.elim0
    refine ⟨congrArg Sum.inr (Subsingleton.elim j j'), ?_⟩
    have h' : ((s : ℝ) : UnitAddCircle) = ((s' : ℝ) : UnitAddCircle) := congrArg Prod.fst h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by simpa using hs) (by simpa using hs')).1 h'
  valence_ne_two _ hv := hv.elim
  valence_ext _ hv := hv.elim
  label _ b := if b then 1 else -1
  involutive := neg_neg
  label_not _ b := by cases b <;> rfl
  X := ∅
  X_subset := empty_subset _
  over _ := true
  card_strand _ hx := hx.elim
  opposite p := p.1.elim0
  transverse p := p.1.elim0

theorem isA2Web_meridianWeb (ε : FlatTorus → SignType) :
    IsA2Web (I := 𝓡∂ 2) ((∅ : Finset FlatTorus) : Set FlatTorus) ε meridianWeb := by
  refine ⟨by rw [Finset.coe_empty]; exact empty_inter _, fun c b => ?_, fun p => p.1.elim0,
    fun v hv => hv.1.elim⟩
  cases b <;> simp [meridianWeb]

def meridianStatedWeb : torusSurface.StatedA2Web where
  ends := ∅
  ends_mem x hx := by simp at hx
  sign _ := 0
  web := ⟨meridianWeb, isA2Web_meridianWeb _⟩
  state _ := 0
  height _ := 0
  height_injOn b := b.elim

def laurentT : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit

def torusSL3 :
    SLThreeStatedSkeinAlgebra torusSurface flatTorusOrientation (LaurentPolynomial ℤ) laurentT
      (UniversalAlgebra torusSurface flatTorusOrientation (LaurentPolynomial ℤ) laurentT) :=
  universal _ _ _ _



abbrev Annulus : Type := UnitAddCircle × Icc (0 : ℝ) 1

def annSign (e : Bool) : ℝ := if e then -1 else 1

def annEnd (e : Bool) : ℝ := if e then 1 else 0

theorem annSign_mul_self (e : Bool) : annSign e * annSign e = 1 := by
  cases e <;> norm_num [annSign]

theorem annSign_mul_nonneg (e : Bool) (t : Icc (0 : ℝ) 1) :
    0 ≤ annSign e * ((t : ℝ) - annEnd e) := by
  obtain ⟨t, h0, h1⟩ := t
  cases e <;> simp [annSign, annEnd] <;> linarith

theorem annEnd_add_mem (e : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    annEnd e + annSign e * u ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [annSign, annEnd] <;> constructor <;> linarith

noncomputable def circ (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm θ

theorem circ_mem {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    circ a θ ∈ Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target (x := θ) h

theorem coe_circ {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    ((circ a θ : ℝ) : UnitAddCircle) = θ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (x := θ) h

theorem circ_coe {a v : ℝ} (h : v ∈ Ioo a (a + 1)) : circ a (v : UnitAddCircle) = v :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv (x := v) h

theorem coe_ne_of_mem {a v : ℝ} (h : v ∈ Ioo a (a + 1)) :
    (v : UnitAddCircle) ≠ (a : UnitAddCircle) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source (x := v) h

noncomputable def annulusChart (c : Bool × Bool) :
    OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![annSign c.2 * ((p.2 : ℝ) - annEnd c.2),
    annSign c.2 * circ (torusWindow c.1) p.1], by simpa using annSign_mul_nonneg c.2 p.2⟩
  invFun x := (((annSign c.2 * x.1 1 : ℝ) : UnitAddCircle),
    projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 * x.1 0))
  source := {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
    annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1}
  target := {x | x.1 0 < 1 ∧ annSign c.2 * x.1 1 ∈ Ioo (torusWindow c.1) (torusWindow c.1 + 1)}
  map_source' p hp := by
    refine ⟨by simpa using hp.2, ?_⟩
    simpa [← mul_assoc, annSign_mul_self] using circ_mem hp.1
  map_target' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    refine ⟨coe_ne_of_mem hx.2, ?_⟩
    rw [projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
    simpa [← mul_assoc, annSign_mul_self] using hx.1
  left_inv' p hp := by
    obtain ⟨θ, t⟩ := p
    obtain ⟨h1, -⟩ := hp
    refine Prod.ext ?_ ?_
    · simpa [← mul_assoc, annSign_mul_self] using coe_circ h1
    · have e : annEnd c.2 + annSign c.2 * (annSign c.2 * ((t : ℝ) - annEnd c.2)) = t := by
        rw [← mul_assoc, annSign_mul_self]; ring
      change projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 *
        (annSign c.2 * ((t : ℝ) - annEnd c.2))) = t
      rw [e, projIcc_val]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
      simp only [add_sub_cancel_left, ← mul_assoc, annSign_mul_self, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [circ_coe hx.2, ← mul_assoc, annSign_mul_self, one_mul]
  open_source := by
    refine (isOpen_compl_singleton.preimage continuous_fst).inter ?_
    exact isOpen_lt (continuous_const.mul ((continuous_subtype_val.comp
      continuous_snd).sub continuous_const)) continuous_const
  open_target := by
    have c0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0))
    have c1 : Continuous fun x : EuclideanHalfSpace 2 => annSign c.2 * x.1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt c0 continuous_const).inter (isOpen_Ioo.preimage c1)
  continuousOn_toFun := by
    have hc : ContinuousOn (fun p : Annulus => circ (torusWindow c.1) p.1)
        {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
          annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1} :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) _).continuousOn_invFun.comp
        continuous_fst.continuousOn fun p hp => hp.1
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (continuous_const.mul ((continuous_subtype_val.comp
          continuous_snd).sub continuous_const)).continuousOn
      · exact continuousOn_const.mul hc)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))

theorem annPick_lt_one {t : ℝ} (_h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) < 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]; linarith
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]; linarith

theorem annPick_boundary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ 0 < annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) ↔ t = 0 ∨ t = 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]
    constructor
    · intro h'; right; by_contra h''; exact h' (by have := lt_of_le_of_ne h1 h''; linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'; left; by_contra h''; exact h' (by have := lt_of_le_of_ne h0 (Ne.symm h''); linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)

noncomputable def annPick (p : Annulus) : Bool × Bool :=
  (torusPick p.1, decide (1 / 2 < (p.2 : ℝ)))

theorem mem_annulusChart_source (p : Annulus) : p ∈ (annulusChart (annPick p)).source :=
  ⟨ne_torusWindow_torusPick _, annPick_lt_one p.2.2.1 p.2.2.2⟩

noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) Annulus where
  atlas := Set.range annulusChart
  chartAt p := annulusChart (annPick p)
  mem_chart_source := mem_annulusChart_source
  chart_mem_atlas _ := ⟨_, rfl⟩

theorem mem_boundary_annulus (p : Annulus) :
    p ∈ (𝓡∂ 2).boundary Annulus ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  change ¬ extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬ 0 < annSign (decide (1 / 2 < (p.2 : ℝ))) *
    ((p.2 : ℝ) - annEnd (decide (1 / 2 < (p.2 : ℝ)))) ↔ _
  exact annPick_boundary p.2.2.1 p.2.2.2

theorem annulusChart_transition (i j : Bool × Bool) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝓡∂ 2).symm ⁻¹' ((annulusChart i).symm ≫ₕ annulusChart j).source ∩
      range (𝓡∂ 2)) :
    ∃ c, ((𝓡∂ 2) ∘ ((annulusChart i).symm ≫ₕ annulusChart j) ∘ (𝓡∂ 2).symm) =ᶠ[𝓝[range (𝓡∂ 2)] x]
      fun y => (annSign j.2 * annSign i.2) • y + c := by
  obtain ⟨⟨hxt, hxs⟩, hxr⟩ := hx
  rw [range_modelWithCornersEuclideanHalfSpace] at hxr
  have hx0 : 0 ≤ x 0 := hxr
  have hx1 : max (x 0) 0 < 1 := hxt.1
  rw [max_eq_left hx0] at hx1
  have h2 : ((annSign i.2 * x 1 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.1 : ℝ) : UnitAddCircle) :=
    hxs.1
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x
  have c1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => annSign i.2 * y 1) (𝓝 x)
      (𝓝 (annSign i.2 * x 1)) :=
    (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).tendsto x
  refine ⟨WithLp.toLp 2 ![annSign j.2 * (annEnd i.2 - annEnd j.2),
    -(annSign j.2 * (toIcoDiv one_pos (torusWindow j.1) (annSign i.2 * x 1) : ℝ))], ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c1.eventually e1),
    nhdsWithin_le_nhds (c0.eventually (gt_mem_nhds hx1))] with y hyr hy1 hy0
  have hyr' : 0 ≤ y 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hyr; exact hyr
  change (WithLp.toLp 2 ![annSign j.2 * ((projIcc 0 1 zero_le_one
    (annEnd i.2 + annSign i.2 * max (y 0) 0) : ℝ) - annEnd j.2),
    annSign j.2 * circ (torusWindow j.1) ((annSign i.2 * y 1 : ℝ) : UnitAddCircle)] :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [max_eq_left hyr', projIcc_of_mem _ (annEnd_add_mem i.2 hyr' hy0), circ, circle_symm_coe,
    ← self_sub_toIcoDiv_zsmul, hy1]
  ext k
  fin_cases k <;> simp <;> ring

instance : IsManifold (𝓡∂ 2) ∞ Annulus :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := annulusChart_transition i j hx
    exact (((contDiff_id.const_smul _).add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq
      (hc.filter_mono (nhdsWithin_mono _ inter_subset_right)) (hc.eq_of_nhdsWithin hx.2))

theorem tangentCoordChange_annulus {x y z : Annulus}
    (hx : z ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy : z ∈ (chartAt (EuclideanHalfSpace 2) y).source) :
    tangentCoordChange (𝓡∂ 2) x y z =
      (annSign (annPick y).2 * annSign (annPick x).2) • ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡∂ 2) x z ∈ (𝓡∂ 2).symm ⁻¹'
      ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ chartAt (EuclideanHalfSpace 2) y).source ∩
        range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨c, hc⟩ := annulusChart_transition (annPick x) (annPick y) hp
  rw [tangentCoordChange_def]
  exact ((((hasFDerivAt_id _).const_smul _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    hc (hc.eq_of_nhdsWithin hp.2)).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hp.2)

theorem mfderiv_extChartAt_annulus {x y : Annulus}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) y =
      (annSign (annPick x).2 * annSign (annPick y).2) • ContinuousLinearMap.id ℝ _ := by
  rw [(mdifferentiableAt_extChartAt hy).mfderiv]
  have h := tangentCoordChange_annulus (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  exact h

noncomputable def annulusOrientation : ManifoldOrientation (𝓡∂ 2) Annulus where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy b b' hb hb'
    rw [mfderiv_extChartAt_annulus hy]
    have hσ : (annSign (annPick x).2 * annSign (annPick y).2) ^ 2 = 1 := by
      rw [mul_pow, sq, sq, annSign_mul_self, annSign_mul_self, one_mul]
    have hd := (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
    change 0 < b.det fun i => (annSign (annPick x).2 * annSign (annPick y).2) • b' i
    rw [(b.det).map_smul_univ (fun _ => _) b', Finset.prod_const, Finset.card_univ]
    simp only [finrank_euclideanSpace, Fintype.card_fin, hσ, one_smul]
    exact hd

def annulusLevel (b : Bool) : Icc (0 : ℝ) 1 :=
  ⟨annEnd b, by cases b <;> norm_num [annEnd]⟩

def annulusEdge (b : Bool) : C(unitInterval, Annulus) :=
  ⟨fun t => ((((t : ℝ) / 2 : ℝ) : UnitAddCircle), annulusLevel b),
    ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.div_const 2)).prodMk
      continuous_const⟩

def annulusSurface : ArcMarkedSurface (𝓡∂ 2) Annulus where
  Edge := Bool
  edge := annulusEdge
  injective := by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    have h1 : ((((s : ℝ) / 2 : ℝ) : UnitAddCircle)) = (((t : ℝ) / 2 : ℝ) : UnitAddCircle) :=
      congrArg Prod.fst h
    have h2 : annEnd a = annEnd b := congrArg (fun p : Annulus => (p.2 : ℝ)) h
    have hab : a = b := by cases a <;> cases b <;> first | rfl | norm_num [annEnd] at h2
    have hs : (s : ℝ) / 2 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have ht : (t : ℝ) / 2 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hst := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) hs ht).1 h1
    exact Prod.ext hab (Subtype.ext (by linarith))
  edge_mem a t := by
    rw [mem_boundary_annulus]
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstance
  t2Space := inferInstance

def arcPath (s : ℝ) : Annulus := (((1 / 4 : ℝ) : UnitAddCircle), projIcc 0 1 zero_le_one s)

theorem arcPath_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ((arcPath s).2 : ℝ) = s := by
  simp only [arcPath, projIcc_of_mem _ hs]

theorem arcPath_one_ne_zero : arcPath 1 ≠ arcPath 0 := fun h => by
  have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
  simp only [arcPath_snd (right_mem_Icc.2 zero_le_one),
    arcPath_snd (left_mem_Icc.2 zero_le_one)] at this
  exact one_ne_zero this


theorem continuous_arcPath : Continuous arcPath :=
  continuous_const.prodMk continuous_projIcc

def arcAff (c : Bool × Bool) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (annSign c.2 * s) • unitX + WithLp.toLp 2 ![-(annSign c.2 * annEnd c.2),
    annSign c.2 * circ (torusWindow c.1) ((1 / 4 : ℝ) : UnitAddCircle)]

theorem extChartAt_arcPath (s : ℝ) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) :
    extChartAt (𝓡∂ 2) (arcPath s) (arcPath s') = arcAff (annPick (arcPath s)) s' := by
  change (WithLp.toLp 2 ![annSign (annPick (arcPath s)).2 *
    (((projIcc 0 1 zero_le_one s') : ℝ) - annEnd (annPick (arcPath s)).2),
    annSign (annPick (arcPath s)).2 * circ (torusWindow (annPick (arcPath s)).1)
      ((1 / 4 : ℝ) : UnitAddCircle)] : EuclideanSpace ℝ (Fin 2)) = _
  rw [projIcc_of_mem _ hs']
  ext k
  fin_cases k <;> simp [arcAff, unitX]; ring

theorem contMDiffOn_arcPath : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ arcPath (Icc 0 1) := by
  intro s hs
  rw [contMDiffWithinAt_iff]
  refine ⟨continuous_arcPath.continuousWithinAt, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, preimage_id_eq, id, inter_univ]
  exact (((contDiff_const.mul contDiff_id).smul contDiff_const).add
    contDiff_const).contDiffWithinAt.congr (fun s' hs' => extChartAt_arcPath s hs')
    (extChartAt_arcPath s hs)

theorem mfderivWithin_arcPath_ne_zero :
    ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) arcPath (Icc 0 1) s ≠ 0 := by
  intro s hs
  have hd := (contMDiffOn_arcPath s hs).mdifferentiableWithinAt (by simp)
  have hf : HasFDerivWithinAt (arcAff (annPick (arcPath s)))
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((annSign (annPick (arcPath s)).2 * 1) • unitX)) (Icc 0 1) s :=
    ((((hasDerivAt_id s).const_mul _).smul_const unitX).add_const _).hasFDerivAt.hasFDerivWithinAt
  rw [hd.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id,
    preimage_id_eq, inter_univ]
  have key : fderivWithin ℝ (extChartAt (𝓡∂ 2) (arcPath s) ∘ arcPath) (Icc 0 1) s = _ :=
    (hf.congr (fun s' hs' => extChartAt_arcPath s hs') (extChartAt_arcPath s hs)).fderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1 0) (key.symm.trans h)
  change _ = (0 : EuclideanSpace ℝ (Fin 2)) 0 at h1
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, mul_one,
    annSign] at h1
  split_ifs at h1 <;> simp [unitX] at h1

theorem card_arcPath_ends {v : Annulus} (hv : v ∈ ({arcPath 0, arcPath 1} : Set Annulus)) :
    Nat.card {p : Fin 1 × Bool // arcPath (if p.2 then 1 else 0) = v} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  rcases hv with rfl | rfl
  · refine ⟨⟨(0, false), rfl⟩, fun ⟨⟨i, b⟩, hb⟩ => ?_⟩
    cases b
    · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
    · exact absurd hb arcPath_one_ne_zero
  · refine ⟨⟨(0, true), rfl⟩, fun ⟨⟨i, b⟩, hb⟩ => ?_⟩
    cases b
    · exact absurd hb arcPath_one_ne_zero.symm
    · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)

def arcWeb : WithCrossings (𝓡∂ 2) Annulus (Neg.neg : SignType → SignType) where
  V := {arcPath 0, arcPath 1}
  finite_V := (finite_singleton _).insert _
  nE := 1
  nC := 0
  edge _ := arcPath
  loop := Fin.elim0
  contMDiffOn_edge _ := contMDiffOn_arcPath
  mfderivWithin_edge_ne_zero _ := mfderivWithin_arcPath_ne_zero
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> simp
  cell_notMem c s hs := by
    rcases c with i | j
    · have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      change arcPath s ∉ ({arcPath 0, arcPath 1} : Set Annulus) ∪ (𝓡∂ 2).boundary Annulus
      rintro ((h | h) | h)
      · have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
        simp only [arcPath_snd hs', arcPath_snd (left_mem_Icc.2 zero_le_one)] at this
        exact hs.1.ne' this
      · have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
        simp only [arcPath_snd hs', arcPath_snd (right_mem_Icc.2 zero_le_one)] at this
        exact hs.2.ne this
      · rw [mem_boundary_annulus, arcPath_snd hs'] at h
        exact h.elim hs.1.ne' hs.2.ne
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · refine ⟨congrArg Sum.inl (Subsingleton.elim i i'), ?_⟩
        have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
        simpa only [Sum.elim_inl, arcPath_snd (Ioo_subset_Icc_self hs),
          arcPath_snd (Ioo_subset_Icc_self hs')] using this
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two _ hv := by rw [card_arcPath_ends hv]; decide
  valence_ext _ hv _ := card_arcPath_ends hv
  label _ b := if b then 1 else -1
  involutive := neg_neg
  label_not _ b := by cases b <;> rfl
  X := ∅
  X_subset := empty_subset _
  over _ := true
  card_strand _ hx := hx.elim
  opposite _ _ _ hp := hp.elim
  transverse _ _ hp := hp.elim

def arcEnds : Finset Annulus := by classical exact {arcPath 0, arcPath 1}

theorem coe_arcEnds : (arcEnds : Set Annulus) = {arcPath 0, arcPath 1} := by
  classical
  simp only [arcEnds, Finset.coe_insert, Finset.coe_singleton]

def arcSign (x : Annulus) : SignType := if (x.2 : ℝ) = 0 then 1 else -1

theorem isA2Web_arcWeb : IsA2Web (I := 𝓡∂ 2) (arcEnds : Set Annulus) arcSign arcWeb := by
  have h0 := arcPath_snd (left_mem_Icc.2 (zero_le_one' ℝ))
  have h1 := arcPath_snd (right_mem_Icc.2 (zero_le_one' ℝ))
  have hV : arcWeb.V ⊆ (𝓡∂ 2).boundary Annulus := by
    rintro v (rfl | rfl)
    · rw [mem_boundary_annulus, h0]; exact Or.inl rfl
    · rw [mem_boundary_annulus, h1]; exact Or.inr rfl
  refine ⟨by rw [coe_arcEnds, inter_eq_left.2 hV]; rfl, fun c b => ?_, fun p _ => ?_,
    fun v hv => (hv.2 (hV hv.1)).elim⟩
  · cases b <;> simp [arcWeb]
  · obtain ⟨i, b⟩ := p
    cases b
    · change (-1 : SignType) = -arcSign (arcPath 0)
      simp [arcSign, h0]
    · change (1 : SignType) = -arcSign (arcPath 1)
      simp [arcSign, h1]

def arcStatedWeb : annulusSurface.StatedA2Web where
  ends := arcEnds
  ends_mem x hx := by
    have hx' : x ∈ (arcEnds : Set Annulus) := hx
    rw [coe_arcEnds] at hx'
    have hq : ((((1 / 2 : ℝ) / 2 : ℝ)) : UnitAddCircle) = ((1 / 4 : ℝ) : UnitAddCircle) := by
      norm_num
    rcases hx' with rfl | rfl
    · refine ⟨false, ⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num,
        Prod.ext hq (Subtype.ext ?_)⟩
      rw [arcPath_snd (left_mem_Icc.2 zero_le_one)]; rfl
    · refine ⟨true, ⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num,
        Prod.ext hq (Subtype.ext ?_)⟩
      rw [arcPath_snd (right_mem_Icc.2 zero_le_one)]; rfl
  sign := arcSign
  web := ⟨arcWeb, isA2Web_arcWeb⟩
  state x := if (x.2 : ℝ) = 0 then 0 else 2
  height x := x.2
  height_injOn _ := by
    refine InjOn.mono inter_subset_left ?_
    rw [coe_arcEnds]
    have h0 := arcPath_snd (left_mem_Icc.2 (zero_le_one' ℝ))
    have h1 := arcPath_snd (right_mem_Icc.2 (zero_le_one' ℝ))
    rintro x (rfl | rfl) y (rfl | rfl) h
    all_goals first
      | rfl
      | (simp only [h0, h1] at h; norm_num at h)

def annulusSL3 :
    SLThreeStatedSkeinAlgebra annulusSurface annulusOrientation (LaurentPolynomial ℤ) laurentT
      (UniversalAlgebra annulusSurface annulusOrientation (LaurentPolynomial ℤ) laurentT) :=
  universal _ _ _ _

end QT.Witnesses.Skein.Graph.Reductive
