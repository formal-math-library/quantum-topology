import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Charts
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.RingTheory.Complex

/-!
# The middle level as an oriented smooth surface

Two charts at corners differ, near any point they share, by a holomorphic function: on each
quarter through the point by a composite of germs, and these agree along a segment of points which
lie in the same quarters, hence everywhere nearby. So the charts form a holomorphic atlas, and the
middle level is an oriented smooth surface.

## Main results

* `analyticAt_transition_aux`, `deriv_transition_ne_zero`: changes of charts are holomorphic with
nowhere zero derivative;
* the instances `ChartedSpace`, `IsManifold` of `Surface T`, and `surfaceOrientation T`.
-/

noncomputable section

open Set Function Metric Filter Module
open scoped Topology Manifold ContDiff

namespace Canon.Kuperberg.TriangulationDiagram

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- Near a point, only quarters through it occur. -/
theorem eventually_mem_range (x₀ : Surface T) :
    ∀ᶠ x in 𝓝 x₀, ∀ F : Flag T, x ∈ range (surfacePoint F) → x₀ ∈ range (surfacePoint F) := by
  have : CompactSpace box := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  refine eventually_all.2 fun F => ?_
  by_cases h : x₀ ∈ range (surfacePoint F)
  · exact .of_forall fun _ _ => h
  · filter_upwards [(isCompact_range (continuous_surfacePoint F)).isClosed.isOpen_compl.mem_nhds h]
      with x hx hx'
    exact absurd hx' hx

theorem eq_of_foldPoint_point_lt {κ κ' : Corner} (h : ‖foldPoint κ' κ.point‖ < 1) : κ' = κ := by
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  have h2 := (Complex.abs_im_le_norm _).trans_lt h
  cases κ <;> cases κ' <;> simp [foldPoint, Corner.point] at h1 h2 ⊢

/-- Where the chart of another corner is also defined, a point is not the corner. -/
theorem ne_point_of_ne {i j : ChartIndex T} (hij : i ≠ j) {F : Flag T} {q : box}
    (hi : surfacePoint F q ∈ cornerDomain i) (hj : surfacePoint F q ∈ cornerDomain j) :
    q.1 ≠ i.1.point := by
  intro e
  obtain ⟨-, hP⟩ := surfacePoint_mem_cornerDomain.1 hi
  obtain ⟨hn, hP'⟩ := surfacePoint_mem_cornerDomain.1 hj
  rw [e] at hn
  obtain ⟨κ, P⟩ := i
  obtain ⟨κ', P'⟩ := j
  cases eq_of_foldPoint_point_lt hn
  exact hij (by rw [show P = P' from Subtype.ext (hP.symm.trans hP')])

/-- Through a point of a quarter other than its corners runs a segment whose points have all the
equalities of its weights. -/
theorem exists_segment {q : box} {i : ChartIndex T} (hn : ‖foldPoint i.1 q.1‖ < 1)
    (hne : q.1 ≠ i.1.point) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∀ᶠ s : ℝ in 𝓝 0, q.1 + s • v ∈ box ∧
      Degenerates (weights (3 / 4) q.1) (weights (3 / 4) (q.1 + s • v)) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_prod.1 q.2
  have near : ∀ t : ℝ, 0 < t → t < 1 → ∀ᶠ s : ℝ in 𝓝 0, t + s ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 => by
    have : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.eventually (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)
  by_cases hx : 0 < q.1.1 ∧ q.1.1 < 1
  · refine ⟨(1, 0), by simp, (near _ hx.1 hx.2).mono fun s hs => ?_⟩
    have hbox : q.1 + s • ((1 : ℝ), (0 : ℝ)) ∈ box :=
      mk_mem_prod (by simpa using ⟨hs.1.le, hs.2.le⟩) (by simpa using ⟨c, d⟩)
    exact ⟨hbox, degenerates_weights three_quarters_mem q.2 (fun h => absurd h hx.1.ne')
      (fun h => absurd h hx.2.ne) (by simp) (by simp)⟩
  · have hy : 0 < q.1.2 ∧ q.1.2 < 1 := by
      by_contra hy
      have h1 : q.1.1 = 0 ∨ q.1.1 = 1 := by
        by_contra h
        rw [not_or] at h
        exact hx ⟨lt_of_le_of_ne a (Ne.symm h.1), lt_of_le_of_ne b h.2⟩
      have h2 : q.1.2 = 0 ∨ q.1.2 = 1 := by
        by_contra h
        rw [not_or] at h
        exact hy ⟨lt_of_le_of_ne c (Ne.symm h.1), lt_of_le_of_ne d h.2⟩
      obtain ⟨κ, hκ⟩ : ∃ κ : Corner, κ.point = q.1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        exacts [⟨.crossing, Prod.ext h1.symm h2.symm⟩, ⟨.upperSide, Prod.ext h1.symm h2.symm⟩,
          ⟨.lowerSide, Prod.ext h1.symm h2.symm⟩, ⟨.centre, Prod.ext h1.symm h2.symm⟩]
      rw [← hκ] at hn
      exact hne (by rw [eq_of_foldPoint_point_lt hn, hκ])
    refine ⟨(0, 1), by simp, (near _ hy.1 hy.2).mono fun s hs => ?_⟩
    have hbox : q.1 + s • ((0 : ℝ), (1 : ℝ)) ∈ box :=
      mk_mem_prod (by simpa using ⟨a, b⟩) (by simpa using ⟨hs.1.le, hs.2.le⟩)
    exact ⟨hbox, degenerates_weights three_quarters_mem q.2 (by simp) (by simp)
      (fun h => absurd h hy.1.ne') (fun h => absurd h hy.2.ne)⟩

/-- A change of charts is holomorphic. -/
theorem analyticAt_transition_aux {i j : ChartIndex T} {z : ℂ} (hz : z ∈ (cornerChart i).target)
    (hj : (cornerChart i).symm z ∈ (cornerChart j).source) :
    AnalyticAt ℂ (cornerChart j ∘ (cornerChart i).symm) z := by
  rcases eq_or_ne i j with rfl | hij
  · exact analyticAt_id.congr
      (((cornerChart i).eventually_right_inverse hz).mono fun w hw => hw.symm)
  have hi := (cornerChart i).map_target hz
  have hzx := (cornerChart i).right_inv hz
  generalize hx₀ : (cornerChart i).symm z = x₀ at hi hj hzx
  obtain ⟨F₀, q, rfl⟩ := surjective_surfacePoint x₀
  have hdi := surfacePoint_mem_cornerDomain.1 hi
  have hdj := surfacePoint_mem_cornerDomain.1 hj
  have hne := ne_point_of_ne hij hi hj
  have hne' := ne_point_of_ne hij.symm hj hi
  -- the composite of germs on a quarter through the point
  have piece : ∀ F : Flag T, surfacePoint F₀ q ∈ range (surfacePoint F) →
      ∃ t : ℂ → ℂ, AnalyticAt ℂ t z ∧ ∀ r : box, surfacePoint F r ∈ cornerDomain i →
        surfacePoint F r ∈ cornerDomain j →
        t (cornerChart i (surfacePoint F r)) = cornerChart j (surfacePoint F r) := by
    rintro F ⟨q', hq'⟩
    obtain rfl := eq_of_surfacePoint_eq hq'
    obtain ⟨α, hα, -, H⟩ := exists_cornerChart_eq
      (surfacePoint_mem_cornerDomain.1 (hq' ▸ hi : surfacePoint F q' ∈ cornerDomain i)).2
    obtain ⟨β, -, -, H'⟩ := exists_cornerChart_eq
      (surfacePoint_mem_cornerDomain.1 (hq' ▸ hj : surfacePoint F q' ∈ cornerDomain j)).2
    have hα0 : α ≠ 0 := fun h => by simp [h] at hα
    refine ⟨fun w => β * germ j.1 (flagSign F) (germInverse i.1 (flagSign F) (w / α)), ?_,
      fun r hr hr' => ?_⟩
    · have hz0 : z / α = germ i.1 (flagSign F) (zCoord (flagSign F) q'.1) := by
        rw [← hzx, ← hq', H q' hdi.1, mul_div_cancel_left₀ _ hα0]
      have h1 : AnalyticAt ℂ (fun w => germInverse i.1 (flagSign F) (w / α)) z :=
        (analyticAt_germInverse _ q'.2 hne).comp_of_eq
          (analyticAt_id.div analyticAt_const hα0) hz0
      refine analyticAt_const.mul ((analyticAt_germ (flagSign F) q'.2 hne').comp_of_eq h1 ?_)
      simp only [hz0, germInverse_germ]
    · rw [H r (surfacePoint_mem_cornerDomain.1 hr).1, H' r (surfacePoint_mem_cornerDomain.1 hr').1]
      simp only [mul_div_cancel_left₀ _ hα0, germInverse_germ]
  choose! t ht htr using piece
  obtain ⟨α₀, hα₀, -, H₀⟩ := exists_cornerChart_eq hdi.2
  -- points of a segment lie in all quarters through the point
  obtain ⟨v, hv, hseg⟩ := exists_segment hdi.1 hne
  set c : ℝ → ℂ := fun s =>
    α₀ * germ i.1 (flagSign F₀) (zCoord (flagSign F₀) (q.1 + s • v)) with hc
  have hzc : Continuous fun s : ℝ => zCoord (flagSign F₀) (q.1 + s • v) := by
    have h : (fun s : ℝ => zCoord (flagSign F₀) (q.1 + s • v)) = fun s : ℝ =>
        orientConj (-flagSign F₀) (((q.1 + s • v).1 : ℂ) + ((q.1 + s • v).2 : ℂ) * Complex.I) :=
      funext fun s => congrArg (orientConj _) (Complex.re_add_im (⟨_, _⟩ : ℂ)).symm
    rw [h]
    exact (continuous_orientConj _).comp (by fun_prop)
  have hlim : Tendsto c (𝓝 0) (𝓝 z) := by
    have h0 : c 0 = z := by
      rw [hc]
      simp only [zero_smul, add_zero]
      rw [← H₀ q hdi.1, hzx]
    rw [← h0]
    exact continuousAt_const.mul
      ((analyticAt_germ (flagSign F₀) q.2 hne).continuousAt.comp_of_eq hzc.continuousAt (by simp))
  have hfold : ∀ κ : Corner, ‖foldPoint κ q.1‖ < 1 →
      ∀ᶠ s : ℝ in 𝓝 0, ‖foldPoint κ (q.1 + s • v)‖ < 1 := fun κ hκ => by
    have h : (fun s : ℝ => foldPoint κ (q.1 + s • v)) = fun s : ℝ =>
        ((|(q.1 + s • v).1 - κ.point.1| : ℝ) : ℂ) +
          ((|(q.1 + s • v).2 - κ.point.2| : ℝ) : ℂ) * Complex.I :=
      funext fun s => (Complex.re_add_im (foldPoint κ _)).symm
    have hcont : Continuous fun s : ℝ => ‖foldPoint κ (q.1 + s • v)‖ := by
      rw [show (fun s : ℝ => ‖foldPoint κ (q.1 + s • v)‖) =
        fun s => ‖(fun s : ℝ => foldPoint κ (q.1 + s • v)) s‖ from rfl, h]
      fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hκ))
  have agree : ∀ F : Flag T, surfacePoint F₀ q ∈ range (surfacePoint F) →
      t F =ᶠ[𝓝 z] t F₀ := by
    intro F hF
    refine ((ht F hF).frequently_eq_iff_eventually_eq (ht F₀ ⟨q, rfl⟩)).1 ?_
    have hev : ∀ᶠ s : ℝ in 𝓝[≠] 0, c s ≠ z ∧ t F (c s) = t F₀ (c s) := by
      filter_upwards [nhdsWithin_le_nhds hseg, nhdsWithin_le_nhds (hfold _ hdi.1),
        nhdsWithin_le_nhds (hfold _ hdj.1), self_mem_nhdsWithin] with s ⟨hbox, hdeg⟩ hni hnj
        (hs : s ≠ 0)
      obtain ⟨q', hq'⟩ := hF
      obtain rfl := eq_of_surfacePoint_eq hq'
      set r : box := ⟨_, hbox⟩
      have hsame : surfacePoint F r = surfacePoint F₀ r := surfacePoint_congr hq' hdeg
      have hri : surfacePoint F₀ r ∈ cornerDomain i :=
        surfacePoint_mem_cornerDomain.2 ⟨hni, hdi.2⟩
      have hrj : surfacePoint F₀ r ∈ cornerDomain j :=
        surfacePoint_mem_cornerDomain.2 ⟨hnj, hdj.2⟩
      have hcs : c s = cornerChart i (surfacePoint F₀ r) := (H₀ r hni).symm
      refine ⟨fun e => ?_, ?_⟩
      · have hrq := eq_of_surfacePoint_eq
          ((cornerChart i).injOn hri hi (hcs.symm.trans (e.trans hzx.symm)))
        have : q'.1 + s • v = q'.1 := congrArg Subtype.val hrq
        exact hv ((smul_eq_zero.1 (add_left_cancel (this.trans (add_zero _).symm))).resolve_left hs)
      · rw [hcs, htr F₀ ⟨q', rfl⟩ r hri hrj, ← hsame, htr F ⟨q', hq'⟩ r (hsame ▸ hri) (hsame ▸ hrj)]
    have htend : Tendsto c (𝓝[≠] 0) (𝓝[≠] z) := tendsto_nhdsWithin_iff.2
      ⟨hlim.mono_left nhdsWithin_le_nhds, hev.mono fun s hs => hs.1⟩
    exact htend.frequently (hev.mono fun s hs => hs.2).frequently
  refine (ht F₀ ⟨q, rfl⟩).congr ?_
  have hall : ∀ᶠ w in 𝓝 z, ∀ F : Flag T, surfacePoint F₀ q ∈ range (surfacePoint F) →
      t F w = t F₀ w := eventually_all.2 fun F => by
    by_cases hF : surfacePoint F₀ q ∈ range (surfacePoint F)
    · exact (agree F hF).mono fun w hw _ => hw
    · exact .of_forall fun w h => absurd h hF
  have hsymm : Tendsto (cornerChart i).symm (𝓝 z) (𝓝 (surfacePoint F₀ q)) :=
    hx₀ ▸ (cornerChart i).continuousAt_symm hz
  filter_upwards [hall, (cornerChart i).open_target.mem_nhds hz,
    hsymm.eventually (eventually_mem_range _),
    hsymm.eventually ((cornerChart j).open_source.mem_nhds hj)] with w hw hwt hwr hwj
  obtain ⟨F, r, hr⟩ := surjective_surfacePoint ((cornerChart i).symm w)
  have hF := hwr F ⟨r, hr⟩
  have hwi := (cornerChart i).map_target hwt
  rw [← hr] at hwi hwj
  rw [← hw F hF, comp_apply, ← hr, ← htr F hF r hwi hwj, hr, (cornerChart i).right_inv hwt]

/-- A change of charts has nowhere zero derivative. -/
theorem deriv_transition_ne_zero {i j : ChartIndex T} {z : ℂ} (hz : z ∈ (cornerChart i).target)
    (hj : (cornerChart i).symm z ∈ (cornerChart j).source) :
    deriv (cornerChart j ∘ (cornerChart i).symm) z ≠ 0 := by
  set w := cornerChart j ((cornerChart i).symm z) with hw
  have hwt : w ∈ (cornerChart j).target := (cornerChart j).map_source hj
  have hwi : (cornerChart j).symm w ∈ (cornerChart i).source := by
    rw [hw, (cornerChart j).left_inv hj]
    exact (cornerChart i).map_target hz
  have h1 := (analyticAt_transition_aux hz hj).differentiableAt.hasDerivAt
  have h2 := (analyticAt_transition_aux hwt hwi).differentiableAt.hasDerivAt
  have hid : (cornerChart i ∘ (cornerChart j).symm) ∘ (cornerChart j ∘ (cornerChart i).symm)
      =ᶠ[𝓝 z] id := by
    filter_upwards [(cornerChart i).open_target.mem_nhds hz,
      ((cornerChart i).continuousAt_symm hz).eventually
        ((cornerChart j).open_source.mem_nhds hj)] with u hu huj
    simp only [comp_apply, id_eq, (cornerChart j).left_inv huj, (cornerChart i).right_inv hu]
  have h3 := ((h2.comp z h1).congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id z)
  exact right_ne_zero_of_mul (h3 ▸ one_ne_zero)

/-- The plane of complex numbers as the Euclidean plane. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The chart at a corner with values in the Euclidean plane. -/
def planeChart (i : ChartIndex T) :
    OpenPartialHomeomorph (Surface T) (EuclideanSpace ℝ (Fin 2)) :=
  (cornerChart i).trans toPlane.toHomeomorph.toOpenPartialHomeomorph

theorem planeChart_source (i : ChartIndex T) : (planeChart i).source = (cornerChart i).source := by
  simp [planeChart]

theorem planeChart_apply (i : ChartIndex T) (x : Surface T) :
    planeChart i x = toPlane (cornerChart i x) :=
  rfl

theorem planeChart_symm_apply (i : ChartIndex T) (z : EuclideanSpace ℝ (Fin 2)) :
    (planeChart i).symm z = (cornerChart i).symm (toPlane.symm z) :=
  rfl

/-- The corner whose chart is the preferred one at a point. -/
def preferredCorner (x : Surface T) : ChartIndex T :=
  (exists_mem_cornerChart_source x).choose

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surface T) where
  atlas := range planeChart
  chartAt x := planeChart (preferredCorner x)
  mem_chart_source x :=
    (planeChart_source _).ge (exists_mem_cornerChart_source x).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem chartAt_eq (x : Surface T) :
    chartAt (EuclideanSpace ℝ (Fin 2)) x = planeChart (preferredCorner x) :=
  rfl

/-- The preferred chart at a corner is the chart of that corner. -/
theorem preferredCorner_cornerPointOf (F : Flag T) (κ : Corner) :
    preferredCorner (cornerPointOf F κ) = ⟨κ, cornerPointOf F κ, F, rfl⟩ := by
  set j := preferredCorner (cornerPointOf F κ) with hj
  have hmem : surfacePoint F ⟨κ.point, κ.point_mem⟩ ∈ cornerDomain j :=
    (exists_mem_cornerChart_source (cornerPointOf F κ)).choose_spec
  by_contra hne
  exact ne_point_of_ne (i := ⟨κ, cornerPointOf F κ, F, rfl⟩) (Ne.symm hne)
    (surfacePoint_mem_cornerDomain.2 ⟨by simp [foldPoint, Complex.norm_def], rfl⟩) hmem rfl

theorem contDiffAt_planeTransition {i j : ChartIndex T} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (planeChart i).target) (hj : (planeChart i).symm z ∈ (planeChart j).source) :
    ContDiffAt ℝ ∞ (planeChart j ∘ (planeChart i).symm) z := by
  rw [planeChart_source, planeChart_symm_apply] at hj
  have hz' : toPlane.symm z ∈ (cornerChart i).target := by simpa [planeChart] using hz
  exact toPlane.contDiff.contDiffAt.comp z
    (((analyticAt_transition_aux hz' hj).contDiffAt (n := ∞)).restrict_scalars ℝ |>.comp z
      toPlane.symm.contDiff.contDiffAt)

instance : IsManifold (𝓡 2) ∞ (Surface T) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ z hz
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq, comp_id, id_comp, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage] at hz ⊢
  exact (contDiffAt_planeTransition hz.1 hz.2).contDiffWithinAt

theorem det_planeTransition_pos {i j : ChartIndex T} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (planeChart i).target) (hj : (planeChart i).symm z ∈ (planeChart j).source) :
    0 < LinearMap.det (fderiv ℝ (planeChart j ∘ (planeChart i).symm) z).toLinearMap := by
  rw [planeChart_source, planeChart_symm_apply] at hj
  have hz' : toPlane.symm z ∈ (cornerChart i).target := by simpa [planeChart] using hz
  set a := deriv (cornerChart j ∘ (cornerChart i).symm) (toPlane.symm z) with ha
  have h1 := ((analyticAt_transition_aux hz' hj).differentiableAt.hasDerivAt.hasFDerivAt
    ).restrictScalars ℝ
  have h2 : HasFDerivAt (planeChart j ∘ (planeChart i).symm)
      ((toPlane.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).comp
          (toPlane.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) z :=
    toPlane.toContinuousLinearEquiv.hasFDerivAt.comp z
      (h1.comp z toPlane.symm.toContinuousLinearEquiv.hasFDerivAt)
  rw [h2.fderiv]
  have hdet : LinearMap.det (((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).toLinearMap =
      Complex.normSq a := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    congr 1
    refine LinearMap.ext fun u => ?_
    simp [mul_comm]
  have hconj := LinearMap.det_conj
    (((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).toLinearMap toPlane.toLinearEquiv
  rw [show (_ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap =
    toPlane.toLinearEquiv.toLinearMap ∘ₗ
      (((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).toLinearMap ∘ₗ
        toPlane.toLinearEquiv.symm.toLinearMap from rfl, hconj, hdet]
  exact Complex.normSq_pos.2 (deriv_transition_ne_zero hz' hj)

/-- The orientation of the middle level by its charts. -/
def surfaceOrientation (T : OrientedSingularManifold V) : ManifoldOrientation (𝓡 2)
    (Surface T) where
  orient _ := euclideanOrientation 2
  eventually_preserves x := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 2)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hy' := mem_chart_source (EuclideanSpace ℝ (Fin 2)) y
    rw [tangentCoordChange_def]
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, modelWithCornersSelf_coe, range_id,
          fderivWithin_univ,
      chartAt_eq]
    have hz : planeChart (preferredCorner y) y ∈ (planeChart (preferredCorner y)).target :=
      (planeChart _).map_source hy'
    refine det_planeTransition_pos hz ?_
    rw [(planeChart _).left_inv hy']
    exact hy

end Canon.Kuperberg.TriangulationDiagram

end
