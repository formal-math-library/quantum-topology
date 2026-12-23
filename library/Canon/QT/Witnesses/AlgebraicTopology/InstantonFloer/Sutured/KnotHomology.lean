import Canon.AlgebraicTopology.InstantonFloer.Sutured.KnotHomology
import Canon.AlgebraicTopology.InstantonFloer.Sutured.KnotHomology.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Set Topology Filter
open scoped Manifold ContDiff Real

namespace QT.Witnesses.AlgebraicTopology.InstantonFloer.Sutured.KnotHomology

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` on the unit circle. -/
noncomputable def window (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- The flat 3-torus `ℝ³ / ℤ³`. -/
abbrev Torus3 : Type := UnitAddCircle × UnitAddCircle × UnitAddCircle

/-- `ℝ × ℝ × ℝ ≃ₜ E³`. -/
noncomputable def tripleHomeo : (ℝ × ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd)
  continuous_invFun := (EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (2 : Fin 3)).continuous)

/-- The circle chart on the window `(window b, window b + 1)`. -/
noncomputable def circleChart (b : Bool) : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (window b)).symm

/-- The chart of the 3-torus on a product of windows. -/
noncomputable def torusChart (c : Bool × Bool × Bool) :
    OpenPartialHomeomorph Torus3 (EuclideanSpace ℝ (Fin 3)) :=
  ((circleChart c.1).prod ((circleChart c.2.1).prod (circleChart c.2.2))).trans
    tripleHomeo.toOpenPartialHomeomorph

/-- The window used at a point of the circle (avoiding the point `1 = 0`). -/
noncomputable def pick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

theorem ne_window_pick (t : UnitAddCircle) : t ≠ ((window (pick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : pick t = true := by simp [pick, h]
    rw [hp, h, window, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : pick t = false := by simp [pick, h]
    rw [hp, window, if_neg Bool.false_ne_true]
    exact h

theorem mem_torusChart_source {c : Bool × Bool × Bool} {q : Torus3}
    (h1 : q.1 ≠ ((window c.1 : ℝ) : UnitAddCircle))
    (h2 : q.2.1 ≠ ((window c.2.1 : ℝ) : UnitAddCircle))
    (h3 : q.2.2 ≠ ((window c.2.2 : ℝ) : UnitAddCircle)) : q ∈ (torusChart c).source := by
  simp only [torusChart, circleChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.symm_source,
    AddCircle.openPartialHomeomorphCoe_target]
  exact ⟨⟨h1, h2, h3⟩, by simp⟩

/-- The 3-torus charted on `E³`. -/
noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Torus3 where
  atlas := Set.range torusChart
  chartAt q := torusChart (pick q.1, pick q.2.1, pick q.2.2)
  mem_chart_source _ := mem_torusChart_source (ne_window_pick _) (ne_window_pick _)
    (ne_window_pick _)
  chart_mem_atlas _ := ⟨_, rfl⟩

theorem torusChart_symm_apply (c : Bool × Bool × Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    (torusChart c).symm x =
      (((x 0 : ℝ) : UnitAddCircle), ((x 1 : ℝ) : UnitAddCircle), ((x 2 : ℝ) : UnitAddCircle)) :=
  rfl

theorem torusChart_apply (c c' : Bool × Bool × Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    torusChart c ((torusChart c').symm x) = WithLp.toLp 2 ![toIcoMod one_pos (window c.1) (x 0),
      toIcoMod one_pos (window c.2.1) (x 1), toIcoMod one_pos (window c.2.2) (x 2)] :=
  rfl

/-- The transition maps of the 3-torus are locally translations. -/
theorem transition_eventuallyEq (i j : Bool × Bool × Bool) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ((torusChart i).symm ≫ₕ torusChart j).source) :
    ∃ c, ((torusChart i).symm ≫ₕ torusChart j : _ → _) =ᶠ[𝓝 x] fun y => y + c := by
  obtain ⟨-, hxs⟩ := hx
  have hs : (((x 0 : ℝ) : UnitAddCircle), ((x 1 : ℝ) : UnitAddCircle),
      ((x 2 : ℝ) : UnitAddCircle)) ∈ (torusChart j).source := hxs
  simp only [torusChart, circleChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.symm_source,
    AddCircle.openPartialHomeomorphCoe_target] at hs
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := hs
  have e0 := eventuallyEq_toIcoDiv_nhds one_pos (window j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h0)
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (window j.2.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h1)
  have e2 := eventuallyEq_toIcoDiv_nhds one_pos (window j.2.2)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto x
  have c1 : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => y 1) (𝓝 x) (𝓝 (x 1)) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.tendsto x
  have c2 : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (𝓝 x) (𝓝 (x 2)) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto x
  refine ⟨WithLp.toLp 2 ![-(toIcoDiv one_pos (window j.1) (x 0) : ℝ),
    -(toIcoDiv one_pos (window j.2.1) (x 1) : ℝ), -(toIcoDiv one_pos (window j.2.2) (x 2) : ℝ)],
    ?_⟩
  filter_upwards [c0.eventually e0, c1.eventually e1, c2.eventually e2] with y hy0 hy1 hy2
  change torusChart j ((torusChart i).symm y) = _
  rw [torusChart_apply, ← self_sub_toIcoDiv_zsmul, ← self_sub_toIcoDiv_zsmul,
    ← self_sub_toIcoDiv_zsmul, hy0, hy1, hy2]
  ext k
  fin_cases k <;> simp [sub_eq_add_neg]

/-- The 3-torus is a smooth 3-manifold. -/
instance : IsManifold (𝓡 3) ∞ Torus3 :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := transition_eventuallyEq i j (x := x) (by simpa using hx.1)
    have hd : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y + c) x :=
      (contDiff_id.add contDiff_const).contDiffAt
    exact (hd.congr_of_eventuallyEq (by simpa using hc)).contDiffWithinAt

/-- The change of charts of the 3-torus has derivative the identity. -/
theorem tangentCoordChange_torus {x y z : Torus3}
    (hx : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    (hy : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :
    tangentCoordChange (𝓡 3) x y z = ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡 3) x z ∈ (𝓡 3).symm ⁻¹'
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y).source ∩ range (𝓡 3) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  have ex : chartAt (EuclideanSpace ℝ (Fin 3)) x = torusChart (pick x.1, pick x.2.1, pick x.2.2) :=
    rfl
  have ey : chartAt (EuclideanSpace ℝ (Fin 3)) y = torusChart (pick y.1, pick y.2.1, pick y.2.2) :=
    rfl
  obtain ⟨c, hc⟩ := transition_eventuallyEq (pick x.1, pick x.2.1, pick x.2.2)
    (pick y.1, pick y.2.1, pick y.2.2) (x := extChartAt (𝓡 3) x z) (by
      have h := hp.1
      rw [ex, ey] at h
      simpa using h)
  have hc' : ((𝓡 3) ∘ ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
      chartAt (EuclideanSpace ℝ (Fin 3)) y) ∘ (𝓡 3).symm) =ᶠ[𝓝 (extChartAt (𝓡 3) x z)]
        fun w => w + c := by
    rw [ex, ey]
    simpa using hc
  rw [tangentCoordChange_def]
  exact (((hasFDerivAt_id _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    (hc'.filter_mono nhdsWithin_le_nhds) hc'.eq_of_nhds).fderivWithin
    ((𝓡 3).uniqueDiffOn _ hp.2)

/-- The orientation of the 3-torus by its charts (all transition maps are translations). -/
noncomputable def torusOrientation : HQFT.ManifoldOrientation (𝓡 3) Torus3 where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) x] with y hy
    rw [tangentCoordChange_torus hy (mem_chart_source _ y)]
    simp

/-- The flat 3-torus `ℝ³ / ℤ³`, a closed connected oriented smooth 3-manifold.
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
noncomputable def flatThreeTorus : InstantonFloer.OrientedThreeManifold where
  Y := Torus3
  orientation := torusOrientation

/-- `ℝ / ℤ ≃ₜ S¹`, `t ↦ e^{2πit}`. -/
noncomputable def circleE : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

/-- `S¹ × S¹ × S¹ ≃ₜ T³`. -/
noncomputable def torusHomeo : (Circle × Circle × Circle) ≃ₜ Torus3 :=
  circleE.symm.prodCongr (circleE.symm.prodCongr circleE.symm)

/-- The tube around `C` in the flat torus: `coordinateTube` read in `T³`. -/
noncomputable def coreTube (p : Circle × ℂ) : Torus3 := torusHomeo (InstantonFloer.coordinateTube p)

theorem continuous_coordinateTube : Continuous InstantonFloer.coordinateTube :=
  continuous_fst.prodMk ((Circle.exp.continuous.comp
    ((Complex.continuous_re.comp continuous_snd).div_const _)).prodMk
    (Circle.exp.continuous.comp ((Complex.continuous_im.comp continuous_snd).div_const _)))

theorem isCompact_solidTorus : IsCompact (univ ×ˢ Metric.closedBall (0 : ℂ) 1 : Set (Circle × ℂ)) :=
  isCompact_univ.prod (isCompact_closedBall 0 1)

/-- The coordinate circle `C = S¹ × 1 × 1` of the flat 3-torus with its product framing, the tube
`coordinateTube` of the module.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
noncomputable def coreFramedKnot : InstantonFloer.FramedKnot flatThreeTorus where
  tube := coreTube
  isEmbedding := by
    have : CompactSpace (univ ×ˢ Metric.closedBall (0 : ℂ) 1 : Set (Circle × ℂ)) :=
      isCompact_iff_compactSpace.mp isCompact_solidTorus
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact (torusHomeo.continuous.comp continuous_coordinateTube).comp continuous_subtype_val
    · intro a b h
      exact Subtype.ext (InstantonFloer.coordinateTube_injOn a.2 b.2 (torusHomeo.injective h))

end QT.Witnesses.AlgebraicTopology.InstantonFloer.Sutured.KnotHomology
