import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxInner
import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter

/-!
# Boxes at the ends of arcs

At an end of an arc there are coordinates in which the arc leaves along the first axis. In a
narrow cone about this axis and near the marked point a diagram consists of the ends with the same
direction, of which there is at most one, so the end has boxes that close in a wedge at the marked
point and lie in any given neighbourhood and cone. The cones of two ends with different
directions meet only at the marked point.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The closed cone of slope `K` about the positive first axis. -/
def axisCone (K : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 1| ≤ K * z 0}

/-- The cone is invariant under positive scaling. -/
lemma smul_mem_axisCone {K r : ℝ} (hr : 0 < r) {z : EuclideanSpace ℝ (Fin 2)} :
    r • z ∈ axisCone K ↔ z ∈ axisCone K := by
  simp only [axisCone, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
  rw [show K * (r * z 0) = r * (K * z 0) by ring, mul_le_mul_iff_of_pos_left hr]

/-- The cone is closed. -/
lemma isClosed_axisCone (K : ℝ) : IsClosed (axisCone K) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- The first coordinate is not negative in the cone. -/
lemma zero_le_of_mem_axisCone {K : ℝ} (hK : 0 < K) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ axisCone K) : 0 ≤ z 0 :=
  (mul_nonneg_iff_of_pos_left hK).1 ((abs_nonneg _).trans hz)

/-- The cones grow with the slope. -/
lemma axisCone_mono {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') : axisCone K ⊆ axisCone K' :=
  fun _ hz => le_trans hz (mul_le_mul_of_nonneg_right h (zero_le_of_mem_axisCone hK hz))

/-- A point of the cone with first coordinate zero is zero. -/
lemma eq_zero_of_mem_axisCone {K : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ axisCone K)
    (h : z 0 = 0) : z = 0 := by
  have h1 : z 1 = 0 := abs_nonpos_iff.1 (le_trans hz (by simp [h]))
  ext i
  fin_cases i <;> simp [h, h1]

/-- A vector off the positive axis is outside all narrow cones. -/
lemma eventually_notMem_axisCone {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0)
    (h : ¬(0 < w 0 ∧ w 1 = 0)) : ∀ᶠ K in 𝓝[>] (0 : ℝ), w ∉ axisCone K := by
  by_cases h1 : w 1 = 0
  · filter_upwards [self_mem_nhdsWithin] with K hK hz
    rcases (zero_le_of_mem_axisCone hK hz).eq_or_lt with h0 | h0
    · exact hw (eq_zero_of_mem_axisCone hz h0.symm)
    · exact h ⟨h0, h1⟩
  · filter_upwards [(((continuous_mul_const (w 0)).tendsto' 0 0 (zero_mul _)).eventually
      (eventually_lt_nhds (abs_pos.2 h1))).filter_mono nhdsWithin_le_nhds] with K hK hz
    exact absurd hz (not_le.2 hK)

/-- The narrow cones about the axes of two alignments with different directions meet at zero. -/
lemma eventually_axisCone_disjoint
    (L L' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : ¬(0 < L (L'.symm (planePoint 1 0)) 0 ∧ L (L'.symm (planePoint 1 0)) 1 = 0)) :
    ∀ᶠ K in 𝓝[>] (0 : ℝ), ∀ z, L z ∈ axisCone K → L' z ∈ axisCone K → z = 0 := by
  have hne : L (L'.symm (planePoint 1 0)) ≠ 0 := fun h0 => by
    have := congrArg (fun z => z 0) ((L'.symm.trans L).injective
      (h0.trans (map_zero (L'.symm.trans L)).symm))
    simp [planePoint] at this
  obtain ⟨K₀, hK₀, hK₀'⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_notMem_axisCone hne h)).exists
  have hU : ∀ᶠ v in 𝓝 (0 : ℝ), L (L'.symm (planePoint 1 v)) ∉ axisCone K₀ :=
    ((L.continuous.comp (L'.symm.continuous.comp (continuous_planePoint.comp
      (Continuous.prodMk continuous_const continuous_id)))).tendsto (0 : ℝ)).eventually
      ((isClosed_axisCone K₀).isOpen_compl.mem_nhds hK₀')
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1 hU
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hK₀).filter_mono nhdsWithin_le_nhds] with K hK hKr hKK₀ z hz hz'
  rcases (zero_le_of_mem_axisCone hK hz').eq_or_lt with h0 | h0
  · exact L'.injective ((eq_zero_of_mem_axisCone hz' h0.symm).trans (map_zero L').symm)
  · exfalso
    refine hrU (y := L' z 1 / L' z 0) ?_ ((smul_mem_axisCone h0).1
      (axisCone_mono hK hKK₀.le ?_))
    · rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
      exact lt_of_le_of_lt hz' (mul_lt_mul_of_pos_right hKr h0)
    · rw [← map_smul, ← map_smul]
      convert hz
      rw [L'.symm_apply_eq]
      ext i
      fin_cases i <;> simp [planePoint, mul_div_cancel₀, h0.ne']

/-- A property that holds near a parameter of the unit interval holds on small windows about it. -/
lemma eventually_forall_near {P : ℝ → Prop} {e : ℝ}
    (h : ∀ᶠ t in 𝓝[Icc 0 1 \ {e}] e, P t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ δ → t ≠ e → P t := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.1 h
  filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hδ t ht htd hne
  exact hs ⟨by rw [mem_ball, Real.dist_eq]; linarith, ht, hne⟩

namespace CurveDiagram

variable {D : CurveDiagram S}

/-- The inward velocity of an end is not zero. -/
lemma endVec_ne_zero (r : D.ends) : D.endVec r ≠ 0 := by
  have h := D.isTransverse.2.2.1 r.1.1 (endParam r.1.2)
    (by rw [isArc_of_mem_ends r]; exact endParam_mem_paramDomain _)
  rw [isArc_of_mem_ends r] at h
  exact smul_ne_zero (by cases r.1.2 <;> simp) h

/-- A parameter at a marked point is an end of an arc. -/
lemma exists_end_of_curve_eq {x : S.carrier} (hx : x ∈ S.marked) {i : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) (hxt : D.curve i t = x) :
    ∃ r : D.ends, r.1.1 = i ∧ endParam r.1.2 = t ∧ D.endPoint r = x := by
  obtain ⟨hi, b, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 (hxt ▸ hx)
  exact ⟨⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl, rfl, hxt⟩

/-- The coordinates in which an end leaves along the first axis. -/
def endCoords (D : CurveDiagram S) (e : D.ends) : PlaneCoords S :=
  PlaneCoords.chart (D.endPoint e) (alignEquiv (D.endVec e) (endVec_ne_zero e) 0)

variable {x : S.carrier} (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))

/-- The velocity at an end in coordinates centred at its point. -/
lemma velocity_end (r : D.ends) (hr : D.endPoint r = x) :
    (PlaneCoords.chart x L).velocity (D.isArc r.1.1) (D.curve r.1.1) (endParam r.1.2) =
      signOf (!r.1.2) • L (D.endVec r) := by
  have hp : D.curve r.1.1 (endParam r.1.2) = x := hr
  rw [PlaneCoords.velocity, hp, PlaneCoords.differential_chart, isArc_of_mem_ends r, endVec,
    endVelocity, ← map_smul, smul_smul]
  cases r.1.2 <;> simp

/-- In coordinates centred at the point of an end the arc leaves in the inward direction. -/
lemma tendsto_end_direction (r : D.ends) (hr : D.endPoint r = x) :
    Tendsto (fun t => |t - endParam r.1.2|⁻¹ • PlaneCoords.chart x L (D.curve r.1.1 t))
      (𝓝[Icc 0 1 \ {endParam r.1.2}] endParam r.1.2) (𝓝 (L (D.endVec r))) := by
  have hi := isArc_of_mem_ends r
  have hp : D.curve r.1.1 (endParam r.1.2) = x := hr
  have he : endParam r.1.2 ∈ paramDomain (D.isArc r.1.1) := by
    rw [hi]; exact endParam_mem_paramDomain _
  have hd : HasDerivWithinAt (PlaneCoords.chart x L ∘ D.curve r.1.1)
      ((PlaneCoords.chart x L).velocity (D.isArc r.1.1) (D.curve r.1.1) (endParam r.1.2))
      (paramDomain (D.isArc r.1.1)) (endParam r.1.2) :=
    PlaneCoords.hasDerivWithinAt_comp (D.isTransverse.contMDiffOn _) he
      (hp ▸ PlaneCoords.mem_chart_source x L)
  rw [velocity_end L r hr, hi] at hd
  have h := (hasDerivWithinAt_iff_tendsto_slope.1 hd).const_smul (signOf (!r.1.2))
  rw [smul_smul, signOf_mul_self, one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨⟨h0, h1⟩, hne⟩ := (ht : t ∈ Icc (0 : ℝ) 1 \ {endParam r.1.2})
  rw [slope, vsub_eq_sub, Function.comp_apply, Function.comp_apply, hp, PlaneCoords.chart_self,
    sub_zero, smul_smul]
  congr 1
  generalize r.1.2 = b at hne ⊢
  cases b <;> simp only [endParam, cond_true, cond_false, Bool.not_true, Bool.not_false,
    signOf_true, signOf_false, sub_zero, mem_singleton_iff] at hne ⊢
  · rw [abs_of_nonneg h0, one_mul]
  · rw [abs_of_nonpos (by linarith), inv_neg, neg_one_mul]

/-- An end whose direction is the first axis is near it a graph with slope near zero. -/
lemma eventually_graph_at_end (r : D.ends) (hr : D.endPoint r = x)
    (hw : 0 < L (D.endVec r) 0) (hw1 : L (D.endVec r) 1 = 0)
    (γ : (PlaneCoords.chart x L).Branch (D.isArc r.1.1) (D.curve r.1.1) (endParam r.1.2))
    {M : ℝ} (hM : 0 < M) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Icc 0 ε ⊆ γ.domain ∧ γ.graph 0 = 0 ∧
      derivWithin γ.graph (Icc 0 ε) 0 = 0 ∧ ∀ u ∈ Icc 0 ε, |γ.graph u| ≤ M * u := by
  have he : endParam r.1.2 ∈ paramDomain (D.isArc r.1.1) := by
    rw [isArc_of_mem_ends r]; exact endParam_mem_paramDomain _
  obtain ⟨-, h0, hg, -, hv⟩ := γ.mem _ he (by simpa using γ.radius_pos.le)
  have hp : D.curve r.1.1 (endParam r.1.2) = x := hr
  have hd : derivWithin γ.graph γ.domain 0 = 0 := by
    have h := congrArg (fun z => z 1) hv
    rw [velocity_end L r hr] at h
    simpa [planePoint, hp, PlaneCoords.chart_self, hw1, signOf_ne_zero, hw.ne'] using h.symm
  rw [hp, PlaneCoords.chart_self] at h0 hg
  replace h0 : (0 : ℝ) ∈ γ.domain := by simpa using h0
  replace hg : γ.graph 0 = 0 := by simpa using hg
  -- a point with positive first coordinate
  obtain ⟨v, hv0, hvm⟩ : ∃ v, 0 < v ∧ v ∈ γ.domain := by
    have hne : (𝓝[Icc 0 1 \ {endParam r.1.2}] endParam r.1.2).NeBot :=
      neBot_punctured (endParam_mem_paramDomain r.1.2 : endParam r.1.2 ∈ Icc (0 : ℝ) 1)
    obtain ⟨t, ht, htI, htr⟩ :=
      ((((PiLp.continuous_apply 2 _ (0 : Fin 2)).tendsto _).comp
        (tendsto_end_direction L r hr)).eventually (eventually_gt_nhds hw)).and
        (eventually_mem_nhdsWithin.and ((show ∀ᶠ t in 𝓝 (endParam r.1.2),
          t ∈ closedBall (endParam r.1.2) γ.radius from
            closedBall_mem_nhds _ γ.radius_pos).filter_mono nhdsWithin_le_nhds)) |>.exists
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul] at ht
    refine ⟨_, pos_of_mul_pos_right ht (inv_nonneg.2 (abs_nonneg _)), (γ.mem t ?_ ?_).2.1⟩
    · rw [isArc_of_mem_ends r]; exact htI.1
    · simpa [Real.dist_eq] using htr
  have hb := γ.abs_sub_le he (M := M)
    (by rw [hp, PlaneCoords.chart_self]; simpa [hd] using hM)
  rw [hp, PlaneCoords.chart_self] at hb
  simp only [PiLp.zero_apply, hg, sub_zero] at hb
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hb
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hv0).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with ε hε hεv hερ
  have hsub : Icc 0 ε ⊆ γ.domain :=
    (Icc_subset_Icc_right hεv.le).trans (γ.convex.ordConnected.out h0 hvm)
  refine ⟨hsub, hg, ?_, fun u hu => ?_⟩
  · rw [derivWithin_subset hsub (uniqueDiffOn_Icc hε _ (left_mem_Icc.2 (le_of_lt hε)))
      (γ.contDiffOn.differentiableOn (by simp) 0 h0), hd]
  · have hud : dist u 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have h : |γ.graph u| ≤ M * |u| := hρs ⟨hud, hsub hu⟩
    rwa [abs_of_nonneg hu.1] at h

variable {A B : CurveDiagram S}

/-- At an end of an arc there is a box in any neighbourhood and any cone about its direction. -/
theorem exists_endBox (e : B.ends) {K₀ : ℝ} (hK₀ : 0 < K₀) {U : Set S.carrier}
    (hU : U ∈ 𝓝 (B.endPoint e)) :
    ∃ X : Box A B, X.IsAtEnd e.1 ∧ ∀ y ∈ X.region.carrier,
      y ∈ U ∧ y ≠ B.endPoint e ∧ y ∈ (B.endCoords e).source ∧
        B.endCoords e y ∈ axisCone K₀ := by
  classical
  set x := B.endPoint e with hxdef
  have hxm : x ∈ S.marked := B.endPoint_mem_marked e
  set L := alignEquiv (B.endVec e) (endVec_ne_zero e) 0
  set κ := PlaneCoords.chart x L
  have hLe : L (B.endVec e) = planePoint 1 0 := alignEquiv_self _ _ _
  have hp : B.curve e.1.1 (endParam e.1.2) = x := rfl
  have hκ0 : κ x = 0 := PlaneCoords.chart_self x L
  -- the other ends at the point and the cone
  set R := Finset.univ.filter fun r : A.ends =>
    A.endPoint r = x ∧ 0 < L (A.endVec r) 0 ∧ L (A.endVec r) 1 = 0
  have hR : ∀ r : R, A.endPoint r.1 = x ∧ 0 < L (A.endVec r.1) 0 ∧ L (A.endVec r.1) 1 = 0 :=
    fun r => (Finset.mem_filter.1 r.2).2
  have hBaxis : ∀ r : B.ends, B.endPoint r = x → 0 < L (B.endVec r) 0 → L (B.endVec r) 1 = 0 →
      r = e := fun r hr h0 h1 => eq_of_endVec hr h0 (L.injective (by
    rw [map_smul, hLe]
    ext i
    fin_cases i <;> simp [planePoint, h1]))
  have hcard : R.card ≤ 1 := by
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    obtain ⟨h1, h2, h3⟩ := hR ⟨r, hr⟩
    obtain ⟨h1', h2', h3'⟩ := hR ⟨r', hr'⟩
    refine eq_of_endVec (h1.trans h1'.symm) (div_pos h2 h2') (L.injective ?_)
    rw [map_smul]
    ext i
    fin_cases i <;> simp [h3, h3', h2'.ne']
  set e₂ := L.symm (planePoint 0 1)
  obtain ⟨K, ⟨hK, hKle⟩, hKA, hKB, hKbd⟩ : ∃ K, (0 < K ∧ K ≤ K₀) ∧
      (∀ r : A.ends, ¬(0 < L (A.endVec r) 0 ∧ L (A.endVec r) 1 = 0) →
        L (A.endVec r) ∉ axisCone K) ∧
      (∀ r : B.ends, ¬(0 < L (B.endVec r) 0 ∧ L (B.endVec r) 1 = 0) →
        L (B.endVec r) ∉ axisCone K) ∧
      (x ∈ S.boundary → |e₂ 0| * K < B.endVec e 0) := by
    have h : ∀ {D : CurveDiagram S}, ∀ᶠ K in 𝓝[>] (0 : ℝ), ∀ r : D.ends,
        ¬(0 < L (D.endVec r) 0 ∧ L (D.endVec r) 1 = 0) → L (D.endVec r) ∉ axisCone K :=
      fun {D} => eventually_all.2 fun r => by
      by_cases hr : 0 < L (D.endVec r) 0 ∧ L (D.endVec r) 1 = 0
      · exact .of_forall fun _ h => absurd hr h
      · exact (eventually_notMem_axisCone ((map_ne_zero_iff L L.injective).2 (endVec_ne_zero r))
          hr).mono fun _ h _ => h
    have hb : ∀ᶠ K in 𝓝[>] (0 : ℝ), x ∈ S.boundary → |e₂ 0| * K < B.endVec e 0 := by
      by_cases hx : x ∈ S.boundary
      · exact ((((continuous_const_mul |e₂ 0|).tendsto' 0 0 (mul_zero _)).eventually
          (eventually_lt_nhds (endVelocity_zero_pos (isArc_of_mem_ends e) _ hx))).filter_mono
            nhdsWithin_le_nhds).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h hx
    exact (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_le_nhds hK₀).filter_mono nhdsWithin_le_nhds)).and (h.and (h.and hb))).exists
  have hsymm : ∀ z, (L.symm z) 0 = z 0 * B.endVec e 0 + z 1 * e₂ 0 := fun z => by
    have hz : z = z 0 • planePoint 1 0 + z 1 • planePoint 0 1 := by
      ext i; fin_cases i <;> simp [planePoint]
    conv_lhs => rw [hz, map_add, map_smul, map_smul, ← hLe, L.symm_apply_apply]
    simp [e₂]
  -- in the boundary case the cone points into the surface
  have hin : x ∈ S.boundary → ∀ z ∈ axisCone K, 0 < z 0 → 0 < (L.symm z) 0 := fun hx z hz h0 => by
    rw [hsymm]
    have h1 : |z 1 * e₂ 0| ≤ K * z 0 * |e₂ 0| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    have h2 := mul_lt_mul_of_pos_right (hKbd hx) h0
    linarith [neg_abs_le (z 1 * e₂ 0)]
  set c₀ := extChartAt (𝓡∂ 2) x x
  have hhalf : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), z ∈ axisCone K →
      0 ≤ (L.symm z + c₀) 0 ∧ (0 < z 0 → 0 < (L.symm z + c₀) 0) := by
    have hc : 0 ≤ c₀ 0 := (chartAt (EuclideanHalfSpace 2) x x).2
    rcases hc.eq_or_lt with h | h
    · have hx : x ∈ S.boundary := by
        refine (𝓡∂ 2).isBoundaryPoint_iff.2 ?_
        rw [frontier_range_modelWithCornersEuclideanHalfSpace]
        exact h
      refine .of_forall fun z hz => ?_
      simp only [PiLp.add_apply, ← h, add_zero]
      rcases (zero_le_of_mem_axisCone hK hz).eq_or_lt with h0 | h0
      · simp [eq_zero_of_mem_axisCone hz h0.symm]
      · exact ⟨(hin hx z hz h0).le, fun _ => hin hx z hz h0⟩
    · filter_upwards [((by fun_prop : Continuous fun z => (L.symm z + c₀) 0).tendsto' 0 _
        (by simp)).eventually (eventually_gt_nhds h)] with z hz _ using ⟨hz.le, fun _ => hz⟩
  have hbdir : ∀ σ ∈ Icc (-K) K, x ∈ S.boundary → (L.symm (planePoint 1 σ)) 0 ≠ 0 := fun σ hσ hx =>
    (hin hx _ (show |planePoint 1 σ 1| ≤ K * planePoint 1 σ 0 by
      simpa [planePoint] using abs_le.2 hσ) (by simp [planePoint])).ne'
  -- the branches along the axis
  have hemem : ∀ {D : CurveDiagram S} (r : D.ends),
      endParam r.1.2 ∈ paramDomain (D.isArc r.1.1) := fun {D} r => by
    rw [isArc_of_mem_ends r]; exact endParam_mem_paramDomain _
  obtain ⟨β⟩ := κ.nonempty_branch (B.isTransverse.contMDiffOn e.1.1) (hemem e)
    (hp ▸ PlaneCoords.mem_chart_source x L) (by
      rw [velocity_end L e rfl, hLe]; simp [planePoint, signOf_ne_zero])
  let α : ∀ r : R, κ.Branch (A.isArc r.1.1.1) (A.curve r.1.1.1) (endParam r.1.1.2) := fun r =>
    (κ.nonempty_branch (A.isTransverse.contMDiffOn r.1.1.1) (hemem r.1)
      (by rw [show A.curve r.1.1.1 _ = x from (hR r).1]; exact PlaneCoords.mem_chart_source x L)
      (by rw [velocity_end L r.1 (hR r).1]; simp [signOf_ne_zero, (hR r).2.1.ne'])).some
  -- the window of parameters
  obtain ⟨δ, ⟨hδ0, hδ2, hδβ⟩, hδα, hδu, hδA, hδB⟩ : ∃ δ,
      (0 < δ ∧ δ < 1 / 2 ∧ δ < β.radius) ∧ (∀ r, δ < (α r).radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |t - endParam e.1.2| ≤ δ → t ≠ endParam e.1.2 →
        0 < κ (B.curve e.1.1 t) 0) ∧
      (∀ r : A.ends, A.endPoint r = x → ¬(0 < L (A.endVec r) 0 ∧ L (A.endVec r) 1 = 0) →
        ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam r.1.2| ≤ δ → t ≠ endParam r.1.2 →
          κ (A.curve r.1.1 t) ∉ axisCone K) ∧
      (∀ r : B.ends, B.endPoint r = x → ¬(0 < L (B.endVec r) 0 ∧ L (B.endVec r) 1 = 0) →
        ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam r.1.2| ≤ δ → t ≠ endParam r.1.2 →
          κ (B.curve r.1.1 t) ∉ axisCone K) := by
    have hout : ∀ {D : CurveDiagram S}, (∀ r : D.ends,
        ¬(0 < L (D.endVec r) 0 ∧ L (D.endVec r) 1 = 0) → L (D.endVec r) ∉ axisCone K) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r : D.ends, D.endPoint r = x →
        ¬(0 < L (D.endVec r) 0 ∧ L (D.endVec r) 1 = 0) →
        ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam r.1.2| ≤ δ → t ≠ endParam r.1.2 →
          κ (D.curve r.1.1 t) ∉ axisCone K := fun {D} hD => eventually_all.2 fun r => by
      by_cases hr : D.endPoint r = x ∧ ¬(0 < L (D.endVec r) 0 ∧ L (D.endVec r) 1 = 0)
      · refine (eventually_forall_near (P := fun t => κ (D.curve r.1.1 t) ∉ axisCone K) ?_).mono
          fun _ h _ _ => h
        filter_upwards [(tendsto_end_direction L r hr.1).eventually_mem
          ((isClosed_axisCone K).isOpen_compl.mem_nhds (hD r hr.2)), self_mem_nhdsWithin]
          with t ht ht'
        exact fun h => ht ((smul_mem_axisCone
          (inv_pos.2 (abs_pos.2 (sub_ne_zero.2 ht'.2)))).2 h)
      · exact .of_forall fun _ h h' => absurd ⟨h, h'⟩ hr
    have hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam e.1.2| ≤ δ →
        t ≠ endParam e.1.2 → 0 < κ (B.curve e.1.1 t) 0 := by
      refine eventually_forall_near ?_
      filter_upwards [(((PiLp.continuous_apply 2 _ (0 : Fin 2)).tendsto _).comp
        (tendsto_end_direction L e rfl)).eventually
        (eventually_gt_nhds (show 0 < L (B.endVec e) 0 by simp [hLe, planePoint]))] with t ht
      simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul] at ht
      exact pos_of_mul_pos_right ht (inv_nonneg.2 (abs_nonneg _))
    exact (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_nhds β.radius_pos).filter_mono nhdsWithin_le_nhds))).and
      ((eventually_all.2 fun r => (eventually_lt_nhds (α r).radius_pos).filter_mono
        nhdsWithin_le_nhds).and (hu.and ((hout hKA).and (hout hKB))))).exists
  -- the nearby points
  set V : Set S.carrier := {y | y ∈ U ∧ (y ∈ S.marked → y = x) ∧
      (∀ i, ∀ t ∈ paramDomain (B.isArc i), B.curve i t = y →
        ∃ t' ∈ paramDomain (B.isArc i), B.curve i t' = x ∧ |t - t'| < δ) ∧
      ∀ i, ∀ t ∈ paramDomain (A.isArc i), A.curve i t = y →
        ∃ t' ∈ paramDomain (A.isArc i), A.curve i t' = x ∧ |t - t'| < δ}
  have hV : V ∈ 𝓝 x := by
    filter_upwards [hU, B.eventually_exists_preimage x hδ0, A.eventually_exists_preimage x hδ0,
      ((S.marked.finite_toSet.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl).mem_nhds
        (show x ∈ ((↑S.marked : Set S.carrier) \ {x})ᶜ from fun h => h.2 rfl)] with y h1 h2 h3 h4
    exact ⟨h1, fun hy => not_not.1 fun hne => h4 ⟨hy, hne⟩, h2, h3⟩
  have hz : ∀ᶠ z in 𝓝 0, z ∈ axisCone K → z ∈ κ.target ∧ κ.invFun z ∈ V ∧
      (0 < z 0 → (𝓡∂ 2).IsInteriorPoint (κ.invFun z)) := by
    have hc : ContinuousWithinAt κ.invFun κ.target 0 :=
      κ.contMDiffOn_invFun.continuousOn 0 (hκ0 ▸ κ.map_source (PlaneCoords.mem_chart_source x L))
    have hV' : ∀ᶠ z in 𝓝[κ.target] 0, κ.invFun z ∈ V :=
      hc.eventually_mem ((PlaneCoords.chart_invFun_zero x L).symm ▸ hV)
    filter_upwards [PlaneCoords.eventually_mem_target x L, eventually_nhdsWithin_iff.1 hV',
      hhalf] with z h1 h2 h3 hz
    have ht := h1 (h3 hz).1
    exact ⟨ht, h2 ht, fun h0 => PlaneCoords.isInteriorPoint_chart_invFun x L ht ((h3 hz).2 h0)⟩
  obtain ⟨ρ, hρ, hrect⟩ := exists_forall_planePoint hz
  -- the size of the box
  set tfar := endParam e.1.2 + signOf (!e.1.2) * δ with htfar
  have htfarI : tfar ∈ Icc (0 : ℝ) 1 ∧ |tfar - endParam e.1.2| ≤ δ ∧ tfar ≠ endParam e.1.2 := by
    rw [htfar]
    generalize e.1.2 = b
    cases b <;> simp only [endParam, cond_true, cond_false, Bool.not_true, Bool.not_false,
      signOf_true, signOf_false, mem_Icc, ne_eq, add_sub_cancel_left, one_mul, neg_one_mul,
      abs_neg, abs_of_pos hδ0, le_refl, true_and] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hgβ := eventually_graph_at_end (x := x) L e rfl (by simp [hLe, planePoint])
    (by simp [hLe, planePoint]) β (half_pos hK)
  have hgα : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r, Icc 0 ε ⊆ (α r).domain ∧ (α r).graph 0 = 0 ∧
      derivWithin (α r).graph (Icc 0 ε) 0 = 0 ∧
      ∀ u ∈ Icc 0 ε, |(α r).graph u| ≤ K / 2 * u :=
    eventually_all.2 fun r => eventually_graph_at_end (x := x) L r.1 (hR r).1 (hR r).2.1
      (hR r).2.2 (α r) (half_pos hK)
  have hKsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ε < ρ :=
    (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually
      (eventually_lt_nhds hρ)).filter_mono nhdsWithin_le_nhds
  have hfar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < κ (B.curve e.1.1 tfar) 0 :=
    (eventually_lt_nhds (hδu _ htfarI.1 htfarI.2.1 htfarI.2.2)).filter_mono nhdsWithin_le_nhds
  have hεsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ρ :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε, hερ, hεKρ, hεfar⟩, hεβ, hεα⟩ :=
    ((eventually_mem_nhdsWithin.and (hεsmall.and (hKsmall.and hfar))).and (hgβ.and hgα)).exists
  replace hε : 0 < ε := hε
  have hband : ∀ {u v : ℝ}, u ∈ Icc 0 ε → v ∈ Icc (-(K * u)) (K * u) →
      planePoint u v ∈ axisCone K ∧ planePoint u v ∈ κ.target ∧
        κ.invFun (planePoint u v) ∈ V ∧
        (0 < u → (𝓡∂ 2).IsInteriorPoint (κ.invFun (planePoint u v))) := by
    intro u v hu hv
    have hc : planePoint u v ∈ axisCone K := by simpa [axisCone, planePoint] using abs_le.2 hv
    have := mul_le_mul_of_nonneg_left hu.2 hK.le
    exact ⟨hc, hrect u v (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) hc⟩
  have hvertex : κ.invFun (planePoint 0 (-(K * 0))) = x := by
    rw [show planePoint 0 (-(K * 0)) = 0 by ext i; fin_cases i <;> simp [planePoint]]
    exact PlaneCoords.chart_invFun_zero x L
  have hlo : derivWithin (fun u => -(K * u)) (Icc 0 ε) 0 = -K :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul K).neg.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hε _ (left_mem_Icc.2 hε.le))).trans (by simp)
  have hhi : derivWithin (fun u => K * u) (Icc 0 ε) 0 = K :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul K).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hε _ (left_mem_Icc.2 hε.le))).trans (by simp)
  let G : GraphRegion S :=
    { coords := κ, a := 0, b := ε, lo := fun u => -(K * u), hi := fun u => K * u
      lt := hε
      contDiffOn_lo := (contDiff_const.mul contDiff_id).neg.contDiffOn
      contDiffOn_hi := (contDiff_const.mul contDiff_id).contDiffOn
      lo_lt_hi := fun u hu => by linarith [mul_pos hK hu.1]
      mem_target := fun u hu v hv => (hband hu hv).2.1
      interior := fun u hu v hv hua => by
        have hu0 : 0 < u := hu.1.lt_of_ne fun h => by simpa using hua h.symm
        obtain ⟨-, ht, hyV, hI⟩ := hband hu hv
        refine ⟨hI hu0, fun hm => hu0.ne' ?_⟩
        have h := κ.right_inv ht
        have hy : κ.invFun (planePoint u v) = x := hyV.2.1 hm
        rw [show κ.toPartialEquiv.symm (planePoint u v) = x from hy, hκ0] at h
        simpa [planePoint] using (congrArg (fun z => z 0) h).symm
      left_end := .inr ⟨by simp, hvertex ▸ hxm, by rw [hlo, hhi]; linarith, fun hb σ hσ w hw => by
        rw [hlo, hhi] at hσ
        rw [hvertex] at hb hw
        have : w = L.symm (planePoint 1 σ) := by
          rw [← hw, PlaneCoords.differential_chart, L.symm_apply_apply]
        exact this ▸ hbdir σ hσ hb⟩ }
  have hclosed : ∀ y ∈ G.closedCarrier, κ y ∈ axisCone K ∧ y ∈ κ.source ∧
      κ y 0 ∈ Icc 0 ε ∧ y ∈ V ∧ (y ≠ x → 0 < κ y 0) := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    obtain ⟨hc, ht, hyV, -⟩ := hband hu hv
    rw [GraphRegion.planePoint_eta] at hc ht hyV
    refine ⟨(κ.right_inv ht).symm ▸ hc, κ.map_target ht, (κ.right_inv ht).symm ▸ hu, hyV,
      fun hne => ?_⟩
    rw [show κ (κ.invFun z) = z from κ.right_inv ht]
    refine hu.1.lt_of_ne fun h => hne ?_
    change κ.invFun z = x
    rw [eq_zero_of_mem_axisCone hc h.symm]
    exact PlaneCoords.chart_invFun_zero x L
  have hwin : ∀ {t : ℝ}, t ∈ Icc (endParam e.1.2 - δ) (endParam e.1.2 + δ) →
      |t - endParam e.1.2| ≤ δ :=
    fun ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let q := R.equivFin
  let X : Box A B :=
    { curve := e.1.1, left := endParam e.1.2 - δ, right := endParam e.1.2 + δ, region := G
      numGraphs := R.card, strand := fun l => (α (q.symm l)).graph
      left_lt_right := by linarith
      right_lt := by linarith
      source := fun t ht => (β.mem t ht.2 ((hwin ht.1).trans hδβ.le)).1
      monotone := fun t ht => (β.mem t ht.2 ((hwin ht.1).trans hδβ.le)).2.2.2.1
      mem_band := fun t ht hu hne => by
        obtain ⟨-, -, hg, -⟩ := β.mem t ht.2 ((hwin ht.1).trans hδβ.le)
        have hu0 : 0 < κ (B.curve e.1.1 t) 0 :=
          hu.1.lt_of_ne (hne (show -(K * (0 : ℝ)) = K * 0 by simp)).symm
        show κ (B.curve e.1.1 t) 1 ∈ Ioo (-(K * _)) (K * _)
        rw [← hg]
        have hb : |β.graph (κ (B.curve e.1.1 t) 0)| < K * κ (B.curve e.1.1 t) 0 :=
          (hεβ.2.2.2 _ hu).trans_lt (mul_lt_mul_of_pos_right (by linarith) hu0)
        exact abs_lt.1 hb
      only_piece := fun i t ht hy => by
        obtain ⟨hc, -, -, hyV, -⟩ := hclosed _ hy
        by_cases hyx : B.curve i t = x
        · exact .inr ⟨by simp [G], by rw [hyx]; exact hvertex.symm⟩
        obtain ⟨t', ht', hxt', hlt⟩ := hyV.2.2.1 i t ht rfl
        obtain ⟨r, rfl, rfl, hr⟩ := exists_end_of_curve_eq hxm ht' hxt'
        rw [isArc_of_mem_ends r] at ht
        by_cases hax : 0 < L (B.endVec r) 0 ∧ L (B.endVec r) 1 = 0
        · obtain rfl := hBaxis r hr hax.1 hax.2
          obtain ⟨h1, h2⟩ := abs_lt.1 hlt
          exact .inl ⟨rfl, 0, fun _ => rfl, by constructor <;> simp <;> linarith⟩
        · exact absurd hc (hδB r hr hax t ht hlt.le fun h => hyx (h ▸ hxt'))
      isSection := fun l => ⟨(α _).contDiffOn.mono (hεα _).1, fun u hu => abs_lt.1
          (lt_of_le_of_lt ((hεα _).2.2.2 u (Ioc_subset_Icc_self hu))
            (mul_lt_mul_of_pos_right (by linarith) hu.1)),
        fun h => absurd h (by simp [G]), fun _ => ⟨by simpa [G] using (hεα _).2.1, by
          show derivWithin (α _).graph (Icc 0 ε) 0 ∈ _
          rw [(hεα _).2.2.1, show derivWithin G.lo (Icc G.a G.b) G.a = -K from hlo,
            show derivWithin G.hi (Icc G.a G.b) G.a = K from hhi]
          exact ⟨by linarith, hK⟩⟩⟩
      strand_mem := fun l => by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨t, ht, htr, hut⟩ :=
          (α (q.symm l)).exists_param u ((hεα _).1 (Ioo_subset_Icc_self hu))
        obtain ⟨hs, -, hg, -⟩ := (α (q.symm l)).mem t ht htr
        refine mem_image.2 ⟨_, t, ht, ?_⟩
        rw [← κ.left_inv hs, ← GraphRegion.planePoint_eta (κ _), ← hg, hut]
        rfl
      exists_strand := fun j s hs hy => by
        obtain ⟨hc, -, hu, hyV, -⟩ := hclosed _ hy
        have hne : A.curve j s ≠ x := fun h => A.isTransverse.notMem_marked hs (h ▸ hxm)
        obtain ⟨t', ht', hxt', hlt⟩ := hyV.2.2.2 j s (innerDomain_subset _ hs) rfl
        obtain ⟨r, rfl, rfl, hr⟩ := exists_end_of_curve_eq hxm ht' hxt'
        have hsI : s ∈ Icc (0 : ℝ) 1 := by
          have := innerDomain_subset _ hs
          rwa [isArc_of_mem_ends r] at this
        by_cases hax : 0 < L (A.endVec r) 0 ∧ L (A.endVec r) 1 = 0
        · have hrR : r ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hax⟩
          refine ⟨q ⟨r, hrR⟩, ?_⟩
          obtain ⟨-, hdom, hg, -, hvel⟩ :=
            (α ⟨r, hrR⟩).mem s (innerDomain_subset _ hs) (hlt.le.trans (hδα _).le)
          rw [Equiv.symm_apply_apply]
          refine ⟨hg.symm, _, hvel.trans (congrArg _ ?_)⟩
          rw [derivWithin_subset (hεα _).1 (uniqueDiffOn_Icc hε _ hu)
            ((α ⟨r, hrR⟩).contDiffOn.differentiableOn (by simp) _ hdom)]
        · exact absurd hc (hδA r hr hax s hsI hlt.le fun h => hne (h ▸ hxt'))
      numGraphs_le := fun _ => hcard }
  have hdiff : κ.differential x (endVelocity S (B.curve e.1.1) e.1.2) = planePoint 1 0 :=
    (PlaneCoords.differential_chart x L _).trans hLe
  refine ⟨X, ⟨rfl, ⟨by linarith [hδ0], by linarith [hδ0]⟩, ?_, by simp [X, G], ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩
  · intro h
    have := hwin h
    generalize e.1.2 = b at this
    cases b <;> simp [endParam] at this <;> linarith
  · exact hvertex.symm
  · show κ (κ.invFun (planePoint 0 (-(K * 0)))) = _
    rw [hvertex, hκ0]
    ext i
    fin_cases i <;> simp [planePoint, X, G]
  · show 0 < κ.differential (κ.invFun (planePoint 0 (-(K * 0)))) _ 0
    rw [hvertex, hdiff]
    simp [planePoint]
  · show _ / _ ∈ Ioo (derivWithin (fun u => -(K * u)) (Icc 0 ε) 0)
      (derivWithin (fun u => K * u) (Icc 0 ε) 0)
    rw [hlo, hhi]
    show κ.differential (κ.invFun (planePoint 0 (-(K * 0)))) _ 1 /
      κ.differential (κ.invFun (planePoint 0 (-(K * 0)))) _ 0 ∈ _
    rw [hvertex, hdiff]
    simpa [planePoint] using hK
  · intro t ht hu
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ht.2
    have hne : t ≠ endParam e.1.2 := fun h => by
      rw [h] at ht01; generalize e.1.2 = b at ht01; cases b <;> simp [endParam] at ht01
    refine ⟨⟨⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩, ?_⟩,
      hδu t (Ioo_subset_Icc_self ht01) (hwin ht.1) hne, hu⟩
    · intro h
      cases hb : e.1.2
      · simp [X, hb, endParam] at h; linarith [ht01.1]
      · have : t = tfar := by simp [X, htfar, hb, endParam] at h ⊢; linarith
        exact hεfar.not_gt (this ▸ hu)
    · intro h
      cases hb : e.1.2
      · have : t = tfar := by simp [X, htfar, hb, endParam] at h ⊢; linarith
        exact hεfar.not_gt (this ▸ hu)
      · simp [X, hb, endParam] at h; linarith [ht01.2]
    · show t ∈ paramDomain (B.isArc e.1.1)
      rw [isArc_of_mem_ends e]
      exact Ioo_subset_Icc_self ht01
  · rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    obtain ⟨hc, ht, hyV, -⟩ := hband (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)
    rw [GraphRegion.planePoint_eta] at hc ht hyV
    refine ⟨hyV.1, fun h => hu.1.ne' ?_, κ.map_target ht, ?_⟩
    · have := κ.right_inv ht
      rw [show κ.toPartialEquiv.symm z = x from h, hκ0] at this
      simpa using (congrArg (fun z => z 0) this).symm
    · show κ (κ.invFun z) ∈ _
      rw [show κ (κ.invFun z) = z from κ.right_inv ht]
      exact axisCone_mono hK hKle hc

end CurveDiagram

end Canon.MarkedSurface

end
