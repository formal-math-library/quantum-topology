import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Riemannian.Volume
import Canon.Riemannian.Witnesses

/-!
# Tests for the volume of a Riemannian manifold

In a manifold with one chart the volume is the integral of the density over the chart. Euclidean
space of positive dimension has infinite volume and that of dimension zero volume one; the open
unit ball with the flat metric has its finite Lebesgue volume, also that of the line with two
overlapping charts; four times the flat metric gives the unit interval twice its length, and
scaling a metric by `c` multiplies the volume by `√(cⁿ)`; three
points have volume three; the empty manifold has volume zero. The horospherical metric of
hyperbolic three-space has the density `e^{2r}`.
-/

namespace Riemannian.VolumeSanity

open scoped Manifold ContDiff ENNReal
open Bundle MeasureTheory Set
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- If the atlas consists of one chart, the volume is the integral of `√(det g_ij)` over its
target. -/
theorem of_atlas_singleton {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : atlas (EuclideanSpace ℝ (Fin n)) M = {e}) :
    Riemannian.volume g = ∫⁻ y in e.target, chartVolumeDensity g e y := by
  refine le_antisymm (iSup_le fun m => iSup_le fun f => iSup_le fun A => iSup_le fun hf =>
    iSup_le fun hA => iSup_le fun hd => ?_) ?_
  · have hfe : ∀ i, f i = e := fun i => by simpa [he] using hf i
    simp only [hfe] at hA hd ⊢
    have hdA : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij =>
      Disjoint.of_image (f := e.symm) (hd hij)
    rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← lintegral_iUnion (fun i => (hA i).1) hdA]
    exact lintegral_mono_set (Set.iUnion_subset fun i => (hA i).2)
  · refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => e) (le_iSup_of_le (fun _ => e.target)
      (le_iSup_of_le (fun _ => by simp [he]) (le_iSup_of_le
        (fun _ => ⟨e.open_target.measurableSet, subset_rfl⟩)
        (le_iSup_of_le (fun i j hij => absurd (Subsingleton.elim i j) hij) ?_)))))
    simp

/-- The Lebesgue measure of Euclidean space of dimension zero is `1`. -/
theorem volume_univ_zero : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  refine le_antisymm ?_ ?_ <;> rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
  · exact measure_mono fun x _ => by
      rw [mem_parallelepiped_iff]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
  · exact measure_mono (Set.subset_univ _)

/-- The density of the flat metric of Euclidean space in its standard chart is `1`. -/
theorem density_flat (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    chartVolumeDensity (flatMetric (EuclideanSpace ℝ (Fin n)))
      (OpenPartialHomeomorph.refl _) y = 1 := by
  have h : (Matrix.of fun i j : Fin n =>
      chartMetric (flatMetric (EuclideanSpace ℝ (Fin n))).inner (OpenPartialHomeomorph.refl _) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
    ext i j
    have := Pinched.chartMetric_refl (fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) y
    change chartMetric (fun _ : EuclideanSpace ℝ (Fin n) =>
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        (OpenPartialHomeomorph.refl _) y _ _ = _
    rw [this]
    rw [innerSL_apply_apply, Matrix.one_apply]
    simp [EuclideanSpace.inner_single_left]
  rw [chartVolumeDensity, h, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]

/-- The volume of Euclidean space is the Lebesgue measure of the whole space. -/
theorem flat (n : ℕ) :
    Riemannian.volume (flatMetric (EuclideanSpace ℝ (Fin n))) =
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [of_atlas_singleton _ chartedSpaceSelf_atlas']
  simp [density_flat]
where
  chartedSpaceSelf_atlas' {n : ℕ} : atlas (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) =
      {OpenPartialHomeomorph.refl _} := Set.ext fun _ => chartedSpaceSelf_atlas

/-- Euclidean space of positive dimension has infinite volume. -/
theorem flat_top (n : ℕ) : Riemannian.volume (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
  rw [flat, measure_univ_of_isAddLeftInvariant]

/-- The one point of Euclidean space of dimension zero has volume one. -/
theorem flat_zero : Riemannian.volume (flatMetric (EuclideanSpace ℝ (Fin 0))) = 1 := by
  rw [flat]
  exact volume_univ_zero

/-- The density of `dr² + e^{2r} (dμ² + dλ²)` is `e^{2r}`, the volume element of hyperbolic
space in horospherical coordinates. -/
theorem density_horospherical (y : EuclideanSpace ℝ (Fin 3)) :
    chartVolumeDensity hyperbolicMetric (OpenPartialHomeomorph.refl _) y =
      ENNReal.ofReal (Real.exp (2 * y 0)) := by
  have hm : chartMetric hyperbolicMetric.inner (OpenPartialHomeomorph.refl _) y =
      warpedMetric Real.exp Real.exp y :=
    Pinched.chartMetric_refl (warpedMetric Real.exp Real.exp) y
  have h : (Matrix.of fun i j : Fin 3 =>
      chartMetric hyperbolicMetric.inner (OpenPartialHomeomorph.refl _) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      Matrix.diagonal ![1, Real.exp (y 0) ^ 2, Real.exp (y 0) ^ 2] := by
    ext i j
    rw [Matrix.of_apply, hm, warpedMetric_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [chartVolumeDensity, h, Matrix.det_diagonal, Fin.prod_univ_three]
  refine congrArg ENNReal.ofReal ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  rw [Real.sqrt_mul_self (sq_nonneg _), sq, ← Real.exp_add, two_mul]

/-- The volume of hyperbolic three-space in horospherical coordinates is `∫ e^{2r}`. -/
theorem horospherical :
    Riemannian.volume hyperbolicMetric =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (Real.exp (2 * y 0)) := by
  rw [of_atlas_singleton _ (Set.ext fun _ => chartedSpaceSelf_atlas)]
  simp [density_horospherical]

/-- The empty manifold has volume zero. -/
theorem of_isEmpty {n : ℕ} {M : Type*} [TopologicalSpace M] [IsEmpty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : Riemannian.volume g = 0 := by
  refine le_antisymm (iSup_le fun m => iSup_le fun f => iSup_le fun A => iSup_le fun _ =>
    iSup_le fun hA => iSup_le fun _ => ?_) zero_le'
  have : ∀ i, A i = ∅ := fun i => Set.eq_empty_of_forall_notMem fun y _ =>
    isEmptyElim ((f i).symm y)
  simp [this]

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- A manifold of dimension zero with three points has volume three. -/
theorem three_points :
    haveI : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
    Riemannian.volume (Pinched.zeroMetric (Fin 3)) = 3 := by
  haveI : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  have hd : ∀ (e : OpenPartialHomeomorph (Fin 3) (EuclideanSpace ℝ (Fin 0))) y,
      chartVolumeDensity (Pinched.zeroMetric (Fin 3)) e y = 1 := fun e y => by
    simp [chartVolumeDensity]
  have hv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := volume_univ_zero
  refine le_antisymm (iSup_le fun m => iSup_le fun f => iSup_le fun A => iSup_le fun _ =>
    iSup_le fun hA => iSup_le fun hdis => ?_) ?_
  · simp only [hd, lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    classical
    have hle : ∀ i, volume (A i) ≤ if (A i).Nonempty then 1 else 0 := fun i => by
      by_cases h : (A i).Nonempty
      · simpa [h, hv] using measure_mono (μ := volume) (Set.subset_univ (A i))
      · simp [Set.not_nonempty_iff_eq_empty.1 h]
    refine (Finset.sum_le_sum fun i _ => hle i).trans ?_
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i => (A i).Nonempty).card ≤ (Finset.univ : Finset (Fin 3)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (f i).symm 0) (fun i _ => Finset.mem_univ _) ?_
      intro i hi j hj hij
      by_contra hne
      obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hj).2
      exact Set.disjoint_left.1 (hdis hne) ⟨a, ha, congrArg (f i).symm (Subsingleton.elim a 0)⟩
        ⟨b, hb, (congrArg (f j).symm (Subsingleton.elim b 0)).trans hij.symm⟩
    exact_mod_cast hcard
  · refine le_iSup_of_le 3 (le_iSup_of_le (fun i => chartAt _ i) (le_iSup_of_le
      (fun i => (chartAt (EuclideanSpace ℝ (Fin 0)) i).target) (le_iSup_of_le
        (fun i => chart_mem_atlas _ i) (le_iSup_of_le (fun i =>
          ⟨(chartAt (EuclideanSpace ℝ (Fin 0)) i).open_target.measurableSet, subset_rfl⟩)
          (le_iSup_of_le ?_ ?_)))))
    · intro i j hij
      simp only [(chartAt (EuclideanSpace ℝ (Fin 0)) i).symm_image_target_eq_source,
        (chartAt (EuclideanSpace ℝ (Fin 0)) j).symm_image_target_eq_source]
      simpa [ChartedSpace.ofDiscreteTopology, chartAt] using hij
    · have ht : ∀ i : Fin 3,
          (chartAt (EuclideanSpace ℝ (Fin 0)) i).target = Set.univ := fun i =>
        Set.eq_univ_of_forall fun y => by
          rw [Subsingleton.elim y (chartAt (EuclideanSpace ℝ (Fin 0)) i i)]
          exact (chartAt _ i).map_source (mem_chart_source _ i)
      simp only [hd, ht, lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_ofNat, le_refl]

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- Three points carry a metric of volume three. -/
theorem exists_three_points :
    haveI : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
    ∃ g : ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : Fin 3 => TangentSpace (𝓡 0) x), Riemannian.volume g = 3 :=
  ⟨_, three_points⟩

/-- The open unit ball of `ℝⁿ` as a manifold with one chart, its inclusion. -/
@[implicit_reducible]
noncomputable def ballChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  haveI : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).singletonChartedSpace

attribute [local instance] ballChartedSpace in
/-- The open unit ball with the flat metric has finite volume, its Lebesgue measure. -/
theorem flat_ball (n : ℕ) :
    ∃ (_ : IsManifold (𝓡 n) ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 => TangentSpace (𝓡 n) x)),
      Riemannian.volume g = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        Riemannian.volume g < ⊤ := by
  haveI : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  have hemb := (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).isOpenEmbedding_subtypeVal
  haveI : IsManifold (𝓡 n) ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hemb.isManifold_singleton
  set e := hemb.toOpenPartialHomeomorph (Subtype.val : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → _)
    with he
  have hatlas : ∀ f ∈ atlas (EuclideanSpace ℝ (Fin n))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1), f = e := fun f hf =>
    e.singletonChartedSpace_mem_atlas_eq (hemb.toOpenPartialHomeomorph_source _) f hf
  have hl : LocalModels.IsLocalMetric fun _ : OpenPartialHomeomorph
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (EuclideanSpace ℝ (Fin n)) =>
      centralMetric (0 : ℝ) := by
    refine SpaceForm.isLocalMetric_of_forall_eq e hatlas ?_ ?_ ?_
    · exact fun y _ => (contDiffAt_centralMetric (by simp)).contDiffWithinAt
    · exact fun y _ u v => centralMetric_symm 0 y u v
    · exact fun y _ u hu => centralMetric_pos (by simp) hu
  refine ⟨inferInstance, LocalModels.metric hl, ?_⟩
  have ht : e.target = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [he, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_val]
  have hd : ∀ y ∈ e.target, chartVolumeDensity (LocalModels.metric hl) e y = 1 := fun y hy => by
    have hm : (Matrix.of fun i j : Fin n => chartMetric (LocalModels.metric hl).inner e y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
      ext i j
      rw [Matrix.of_apply, hl.chartMetric_metric (Set.mem_singleton e) hy,
        SpaceForm.centralMetric_zero, innerSL_apply_apply,
        Matrix.one_apply]
      simp [EuclideanSpace.inner_single_left]
    rw [chartVolumeDensity, hm, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  have hv : Riemannian.volume (LocalModels.metric hl) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [of_atlas_singleton _ (Set.eq_singleton_iff_unique_mem.2 ⟨rfl, hatlas⟩),
      setLIntegral_congr_fun e.open_target.measurableSet hd, setLIntegral_const, one_mul, ht]
  exact ⟨hv, hv ▸ measure_ball_lt_top⟩

/-- The unit ball of the line with the two charts `x ↦ x` and `x ↦ -x` has its length as volume:
what lies in several charts is counted once. -/
theorem flat_ball_two_charts :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (_ : IsManifold (𝓡 1) ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 => TangentSpace (𝓡 1) x))
      (e f : OpenPartialHomeomorph (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (EuclideanSpace ℝ (Fin 1))),
      e ≠ f ∧ (∀ h ∈ ({e, f} : Set _), h ∈ atlas (EuclideanSpace ℝ (Fin 1))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
        h.target = Metric.ball 0 1 ∧ ∀ y ∈ h.target, chartVolumeDensity g h y = 1) ∧
      Riemannian.volume g = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  set E := EuclideanSpace ℝ (Fin 1)
  set B := Metric.ball (0 : E) 1
  haveI : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let e : OpenPartialHomeomorph B E :=
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val
  let f : OpenPartialHomeomorph B E := e.transHomeomorph (Homeomorph.neg E)
  have hte : e.target = B := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_val]
  have htf : f.target = B := by
    show (Homeomorph.neg E).symm ⁻¹' e.target = B
    rw [hte]
    ext y
    simp [B]
  -- every chart is the inclusion up to a sign
  have key : ∀ h ∈ ({e, f} : Set _), h.source = univ ∧ h.target = B ∧
      ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x : B, h x = L x := by
    rintro h (rfl | rfl)
    · exact ⟨rfl, hte, LinearIsometryEquiv.refl ℝ E, fun _ => rfl⟩
    · exact ⟨rfl, htf, LinearIsometryEquiv.neg ℝ, fun _ => rfl⟩
  letI cs : ChartedSpace E B :=
    { atlas := {e, f}, chartAt := fun _ => e, mem_chart_source := fun _ => mem_univ _,
      chart_mem_atlas := fun _ => Or.inl rfl }
  have hsymm : ∀ h ∈ ({e, f} : Set _), ∀ L : E ≃ₗᵢ[ℝ] E, (∀ x : B, h x = L x) →
      ∀ y ∈ h.target, ((h.symm y : B) : E) = L.symm y := fun h _ L hL y hy =>
    L.injective (by rw [L.apply_symm_apply, ← hL, h.right_inv hy])
  have trans : ∀ h ∈ ({e, f} : Set _), ∀ h' ∈ ({e, f} : Set _), ∀ y ∈ h.target,
      ∃ L : E ≃ₗᵢ[ℝ] E, (h' ∘ h.symm) =ᶠ[nhds y] L := by
    intro h hh h' hh' y hy
    obtain ⟨-, -, L, hL⟩ := key h hh
    obtain ⟨-, -, L', hL'⟩ := key h' hh'
    refine ⟨L.symm.trans L', Filter.eventuallyEq_of_mem (h.open_target.mem_nhds hy) fun z hz => ?_⟩
    show h' (h.symm z) = L' (L.symm z)
    rw [hL', hsymm h hh L hL z hz]
  haveI : IsManifold (𝓡 1) ∞ B := isManifold_of_contDiffOn _ _ _ fun h h' hh hh' => by
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, range_id, inter_univ, preimage_id_eq, id_eq]
    intro y hy
    obtain ⟨L, hL⟩ := trans h hh h' hh' y hy.1
    exact (L.contDiff.contDiffAt.congr_of_eventuallyEq hL).contDiffWithinAt
  have hl : LocalModels.IsLocalMetric fun _ : OpenPartialHomeomorph B E =>
      fun _ : E => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ _ u v => ?_, fun _ _ _ _ u hu => ?_,
      fun h hh h' hh' x hx _ u v => ?_⟩
    · exact real_inner_comm v u
    · exact real_inner_self_pos.2 hu
    · obtain ⟨L, hL⟩ := trans h hh h' hh' (h x) (h.map_source hx)
      rw [hL.fderiv_eq, show fderiv ℝ (L : E → E) (h x) = L.toContinuousLinearEquiv from
        L.toContinuousLinearEquiv.fderiv]
      exact (L.inner_map_map u v).symm
  have hd : ∀ h ∈ ({e, f} : Set _), ∀ y ∈ h.target,
      chartVolumeDensity (LocalModels.metric hl) h y = 1 := fun h hh y hy => by
    have hm : (Matrix.of fun i j : Fin 1 => chartMetric (LocalModels.metric hl).inner h y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
      ext i j
      rw [Matrix.of_apply, hl.chartMetric_metric hh hy, innerSL_apply_apply, Matrix.one_apply,
        Subsingleton.elim i j, if_pos rfl, EuclideanSpace.inner_single_left]
      simp
    rw [chartVolumeDensity, hm, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  refine ⟨cs, inferInstance, LocalModels.metric hl, e, f, ?_, fun h hh =>
    ⟨hh, (key h hh).2.1, hd h hh⟩, le_antisymm ?_ ?_⟩
  · intro he
    have h1 : (EuclideanSpace.single 0 (1 / 2) : E) ∈ B := by
      simp [B]
      norm_num
    have h2 := congrArg (fun h : OpenPartialHomeomorph B E => h ⟨_, h1⟩ 0) he
    have h3 : (1 / 2 : ℝ) = -(1 / 2) := by
      refine (Eq.trans ?_ h2).trans ?_
      · show _ = (EuclideanSpace.single 0 (1 / 2) : E) 0
        simp
      · show -(EuclideanSpace.single 0 (1 / 2) : E) 0 = _
        simp
    norm_num at h3
  · refine iSup_le fun m => iSup_le fun h => iSup_le fun A => iSup_le fun hh => iSup_le fun hA =>
      iSup_le fun hdis => ?_
    choose hs ht L hL using fun i => key (h i) (hh i)
    let A' : Fin m → Set E := fun i => L i ⁻¹' A i
    have hval : ∀ i, A' i = Subtype.val '' ((h i).symm '' A i) := fun i => by
      ext z
      constructor
      · intro hz
        exact ⟨_, mem_image_of_mem _ hz, (hsymm _ (hh i) _ (hL i) _ ((hA i).2 hz)).trans
          ((L i).symm_apply_apply z)⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        show L i _ ∈ A i
        rwa [hsymm _ (hh i) _ (hL i) _ ((hA i).2 hy), (L i).apply_symm_apply]
    have hvol : ∀ i, ∫⁻ y in A i, chartVolumeDensity (LocalModels.metric hl) (h i) y =
        volume (A' i) := fun i => by
      rw [setLIntegral_congr_fun (hA i).1 fun y hy => hd _ (hh i) y ((hA i).2 hy),
        setLIntegral_const, one_mul]
      exact ((L i).measurePreserving.measure_preimage (hA i).1.nullMeasurableSet).symm
    simp only [hvol]
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← measure_iUnion
      (fun i j hij => by
        show Disjoint (A' i) (A' j)
        rw [hval i, hval j]
        exact (hdis hij).image Subtype.val_injective.injOn (subset_univ _) (subset_univ _))
      fun i => (L i).continuous.measurable (hA i).1]
    refine measure_mono (iUnion_subset fun i => ?_)
    show A' i ⊆ _
    rw [hval i]
    exact (image_subset_range _ _).trans_eq Subtype.range_val
  · refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => e) (le_iSup_of_le (fun _ => e.target)
      (le_iSup_of_le (fun _ => Or.inl rfl) (le_iSup_of_le
        (fun _ => ⟨e.open_target.measurableSet, subset_rfl⟩)
        (le_iSup_of_le (fun i j hij => absurd (Subsingleton.elim i j) hij) ?_)))))
    rw [Fin.sum_univ_one, setLIntegral_congr_fun e.open_target.measurableSet (hd e (Or.inl rfl)),
      setLIntegral_const, one_mul, hte]

/-- A metric `c` times another has `√(cⁿ)` times its volume. -/
theorem volume_scale {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x u v, g'.inner x u v = c * g.inner x u v) :
    Riemannian.volume g' = ENNReal.ofReal (Real.sqrt (c ^ n)) * Riemannian.volume g := by
  have hd : ∀ e y, chartVolumeDensity g' e y =
      ENNReal.ofReal (Real.sqrt (c ^ n)) * chartVolumeDensity g e y := fun e y => by
    have hm : (Matrix.of fun i j : Fin n => chartMetric g'.inner e y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) = c • Matrix.of fun i j : Fin n =>
          chartMetric g.inner e y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact h _ _ _
    rw [chartVolumeDensity, chartVolumeDensity, hm, Matrix.det_smul, Fintype.card_fin,
      Real.sqrt_mul (pow_nonneg hc n), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp only [Riemannian.volume, hd, ENNReal.mul_iSup, Finset.mul_sum,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

attribute [local instance] ballChartedSpace in
/-- The unit interval with the metric `4 dx²` has twice its Lebesgue measure as volume. -/
theorem quadrupled_ball :
    ∀ [IsManifold (𝓡 1) ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)]
      (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 => TangentSpace (𝓡 1) x)),
      (∀ e ∈ atlas (EuclideanSpace ℝ (Fin 1)) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
        ∀ y ∈ e.target, ∀ u v, chartMetric g.inner e y u v = 4 * inner ℝ u v) →
      Riemannian.volume g = 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro _ g hg
  haveI : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := ⟨⟨0, by simp⟩⟩
  have hemb :=
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (ε := 1)).isOpenEmbedding_subtypeVal
  set e := hemb.toOpenPartialHomeomorph
    (Subtype.val : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 → _) with he
  have hatlas : atlas (EuclideanSpace ℝ (Fin 1))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = {e} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨rfl,
      e.singletonChartedSpace_mem_atlas_eq (hemb.toOpenPartialHomeomorph_source _)⟩
  have hd : ∀ y ∈ e.target, chartVolumeDensity g e y = 2 := fun y hy => by
    rw [chartVolumeDensity, Matrix.det_fin_one, Matrix.of_apply, hg e (hatlas ▸ rfl) y hy,
      EuclideanSpace.inner_single_left]
    simp [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  rw [of_atlas_singleton _ hatlas, setLIntegral_congr_fun e.open_target.measurableSet hd,
    setLIntegral_const, he, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Subtype.range_val]

attribute [local instance] ballChartedSpace in
/-- There is such a metric, so that the interval has a finite positive volume for it, twice its length. -/
theorem exists_quadrupled_ball :
    ∃ (_ : IsManifold (𝓡 1) ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 => TangentSpace (𝓡 1) x)),
      Riemannian.volume g = 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
        Riemannian.volume g ≠ ⊤ ∧ Riemannian.volume g ≠ 0 := by
  haveI : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := ⟨⟨0, by simp⟩⟩
  have hemb :=
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (ε := 1)).isOpenEmbedding_subtypeVal
  haveI hM : IsManifold (𝓡 1) ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    hemb.isManifold_singleton
  have hatlas := (hemb.toOpenPartialHomeomorph
    (Subtype.val : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 → _)).singletonChartedSpace_mem_atlas_eq
    (hemb.toOpenPartialHomeomorph_source _)
  have hl := SpaceForm.isLocalMetric_of_forall_eq _ hatlas
    (g := fun _ : EuclideanSpace ℝ (Fin 1) => (4 : ℝ) • (innerSL ℝ :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    contDiffOn_const (fun _ _ u v => congrArg (4 * ·) (real_inner_comm v u))
    (fun _ _ u hu => mul_pos (by norm_num) (real_inner_self_pos.2 hu))
  have hv := quadrupled_ball (LocalModels.metric hl)
    fun e he y hy u v => by rw [hl.chartMetric_metric he hy]; rfl
  exact ⟨hM, LocalModels.metric hl, hv, hv ▸ ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne,
    hv ▸ mul_ne_zero (by norm_num) (Metric.measure_ball_pos volume _ one_pos).ne'⟩

end Riemannian.VolumeSanity
