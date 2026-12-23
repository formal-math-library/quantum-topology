/-
Tests for the Friedrichs mollification of sections.
-/
import Canon.Lemmas.Published5.Mollification
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tests for the Friedrichs mollification of sections

* Every vector bundle over a closed manifold has finitely many charts with cut-offs
  (`exists_nonempty_cutOffCharts`), and conversely finitely many such charts make the manifold
  compact (`compactSpace`).
* The readings in the charts, carried back, add up to the section (`sum_smul_symmL_reading`), and a
  continuous section is the limit of its mollifications (`tendsto_mollify`).
* The mollification is smooth, also if the section is not continuous (`contMDiff_mollify`).
* Near a point at which one of the cut-offs is `1`, the mollification is the convolution with the
  normalised bump in the chart, as in the paper of Friedrichs (`exists_mollify_eq`).
* When the radius is small, the second cut-offs change nothing (`exists_mollify_eq_sum`).
-/

namespace Published5.Friedrichs.CutOffCharts

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff Convolution Manifold Topology

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] {ι : Type*}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- **Every vector bundle over a closed manifold has finitely many charts with cut-offs.** -/
theorem exists_nonempty_cutOffCharts [CompactSpace X] [T2Space X] [IsManifold (𝓡 n) ∞ X] :
    ∃ t : Finset X, Nonempty (CutOffCharts n F V t) := by
  let U (x : X) : Set X := (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
    (trivializationAt F V x).baseSet
  have hU (x : X) : IsOpen (U x) := (chartAt _ x).open_source.inter (Trivialization.open_baseSet _)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ =>
    mem_iUnion.2 ⟨x, mem_chart_source _ x, mem_baseSet_trivializationAt F V x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun x : t => U x) (fun x => hU x) (ht.trans (iUnion_subtype (· ∈ t) fun x => U x).ge)
  choose v hv hfv hvU using fun x : t =>
    normal_exists_closure_subset (isClosed_tsupport (f x)) (hU x) (hf x)
  choose g hg hgv hg' using fun x : t => exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 n)
    (n := ⊤) (isClosed_tsupport (f x)) ((hfv x).trans (hv x).interior_eq.ge)
  exact ⟨t, ⟨{
    chart := fun x => chartAt _ x
    chart_mem := fun x => IsManifold.chart_mem_maximalAtlas _
    triv := fun x => trivializationAt F V x
    memTrivializationAtlas_triv := fun x => inferInstance
    cutOff := f
    plateau := g
    plateau_eq_one := hg
    hasCompactSupport_plateau := fun x => HasCompactSupport.of_compactSpace _
    tsupport_plateau := fun x => (closure_mono fun y (hy : g x y ≠ 0) =>
      by_contra fun h => hy (hgv x y h)).trans (hvU x) }⟩⟩

/-- Finitely many charts with cut-offs exist on compact manifolds only. -/
theorem compactSpace [Finite ι] (A : CutOffCharts n F V ι) : CompactSpace X := by
  refine ⟨(isCompact_iUnion fun i => A.hasCompactSupport_cutOff i).of_isClosed_subset isClosed_univ
    fun x _ => ?_⟩
  obtain ⟨i, hi⟩ := A.cutOff.exists_pos_of_mem (mem_univ x)
  exact mem_iUnion.2 ⟨i, subset_tsupport _ hi.ne'⟩

variable [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  (A : CutOffCharts n F V ι)

/-- **The readings, carried back to the manifold, add up to the section.** -/
theorem sum_smul_symmL_reading [Fintype ι] (s : ∀ x, V x) (x : X) :
    ∑ i, A.plateau i x • (A.triv i).symmL ℝ x (A.reading s i (A.chart i x)) = s x := by
  have h (i : ι) : A.plateau i x • (A.triv i).symmL ℝ x (A.reading s i (A.chart i x)) =
      A.cutOff i x • s x := by
    by_cases hx : x ∈ tsupport (A.plateau i)
    · obtain ⟨h₁, h₂⟩ := A.tsupport_plateau i hx
      rw [A.reading_apply s i h₁, map_smul, Trivialization.symmL_continuousLinearMapAt _ h₂,
        smul_smul]
      by_cases hx' : x ∈ tsupport (A.cutOff i)
      · rw [A.plateau_apply_of_mem i hx', one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport fun h =>
        hx (A.tsupport_cutOff_subset i h), zero_smul, zero_smul]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
    A.cutOff.sum_eq_one (mem_univ x), one_smul]

/-- The readings of a continuous section are continuous. -/
theorem continuous_reading {s : ∀ x, V x}
    (hs : Continuous fun x => (⟨x, s x⟩ : TotalSpace F V)) (i : ι) :
    Continuous (A.reading s i) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ A.chart i '' tsupport (A.cutOff i)
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨h₁, h₂⟩ := A.tsupport_plateau i (A.tsupport_cutOff_subset i hx)
    have hy := (A.chart i).map_source h₁
    have hc : ContinuousAt (A.chart i).symm (A.chart i x) := (A.chart i).continuousAt_symm hy
    have hx' : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv h₁
    have hb : ∀ᶠ z in 𝓝 (A.chart i x), (A.chart i).symm z ∈ (A.triv i).baseSet :=
      hc.eventually ((A.triv i).open_baseSet.mem_nhds (hx'.symm ▸ h₂))
    have key : ContinuousAt (fun z => A.cutOff i z • (A.triv i ⟨z, s z⟩).2) x :=
      (A.cutOff i).contMDiff.continuous.continuousAt.smul <| continuous_snd.continuousAt.comp <|
        ((A.triv i).continuousAt ((A.triv i).mem_source.2 h₂)).comp hs.continuousAt
    refine ContinuousAt.congr (f := (fun z => A.cutOff i z • (A.triv i ⟨z, s z⟩).2) ∘
      (A.chart i).symm) ((hx'.symm ▸ key).comp hc) ?_
    filter_upwards [hb, (A.chart i).open_target.mem_nhds hy] with z hz hz'
    rw [reading, indicator_of_mem hz', Function.comp_apply, Function.comp_apply,
      Trivialization.continuousLinearMapAt_apply_of_mem _ _ hz]
  · refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [(A.isCompact_image_tsupport i).isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (Function.notMem_support.1 fun h => hz (A.support_reading_subset s i h)).symm

variable [Fintype ι]

/-- **A continuous section is the limit of its mollifications** when the radius tends to `0`. -/
theorem tendsto_mollify [CompleteSpace F] {s : ∀ x, V x}
    (hs : Continuous fun x => (⟨x, s x⟩ : TotalSpace F V)) {α : Type*} {l : Filter α}
    {φ : α → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ : Tendsto (fun a => (φ a).rOut) l (𝓝 0)) (x : X) :
    Tendsto (fun a => A.mollify (φ a) s x) l (𝓝 (s x)) := by
  let e := (trivializationAt F V x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt F V x)
  have : ContinuousAdd (V x) := Topology.IsInducing.continuousAdd e e.toHomeomorph.isInducing
  have : ContinuousConstSMul ℝ (V x) :=
    Topology.IsInducing.continuousConstSMul e.toHomeomorph.isInducing id (map_smul e _ _)
  rw [← A.sum_smul_symmL_reading s x]
  exact tendsto_finsetSum _ fun i _ => ((((A.triv i).symmL ℝ x).continuous.tendsto _).comp
    (ContDiffBump.convolution_tendsto_right_of_continuous hφ (A.continuous_reading hs i)
      _)).const_smul _

/-- **The mollification is smooth**, for every section whose readings can be integrated. -/
theorem contMDiff_mollify [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {s : ∀ x, V x}
    (hs : ∀ i, LocallyIntegrable (A.reading s i)) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => (⟨x, A.mollify φ s x⟩ : TotalSpace F V) := by
  have hc (i : ι) : ContDiff ℝ ∞
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading s i) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed (hs i)
  refine ContMDiff.sum_section fun i _ => ContMDiffOn.smul_section_of_tsupport
    (u := (A.chart i).source ∩ (A.triv i).baseSet) (A.plateau i).contMDiff.contMDiffOn
    ((A.chart i).open_source.inter (A.triv i).open_baseSet) (A.tsupport_plateau i) ?_
  refine ((A.triv i).contMDiffOn_section_iff ((A.chart i).open_source.inter
    (A.triv i).open_baseSet) inter_subset_right).2 ?_
  refine ((hc i).contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas
    (A.chart_mem i)).mono inter_subset_left)).congr fun x hx => ?_
  rw [Trivialization.symmL_apply _ hx.2, Trivialization.apply_mk_symm _ hx.2]
  rfl

/-- Near a point at which the function `i` of the partition of unity is `1`, a section is mollified
in the chart `i`, by the convolution with the normalised bump: its value is the average over a ball
with the weights of the bump. -/
theorem exists_mollify_eq {i : ι} {x : X} (hx : ∀ᶠ y in 𝓝 x, A.cutOff i y = 1) :
    ∃ δ > (0 : ℝ), ∀ φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)), φ.rOut < δ → ∀ s : ∀ x, V x,
      A.mollify φ s x = (A.triv i).symmL ℝ x (∫ t, φ.normed volume t •
        (A.triv i).continuousLinearMapAt ℝ ((A.chart i).symm (A.chart i x - t))
          (s ((A.chart i).symm (A.chart i x - t)))) := by
  classical
  -- the cut-offs near `x`, read in the charts that contain `x`
  have h₀ (j : ι) : ∀ᶠ y in 𝓝 x, A.cutOff j y = if j = i then 1 else 0 := by
    filter_upwards [hx] with y hy
    split_ifs with h
    · rw [h, hy]
    · have h₁ := A.cutOff.sum_eq_one (mem_univ y)
      rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy,
        add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun k _ => A.cutOff.nonneg k y] at h₁
      exact h₁ j (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)
  have h₁ (j : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ (A.chart j).source → ∀ z ∈ ball (A.chart j x) δ,
      z ∈ (A.chart j).target ∧ A.cutOff j ((A.chart j).symm z) = if j = i then 1 else 0 := by
    by_cases hj : x ∈ (A.chart j).source
    · have ht : ∀ᶠ z in 𝓝 (A.chart j x), z ∈ (A.chart j).target :=
        (A.chart j).open_target.mem_nhds ((A.chart j).map_source hj)
      have hc := (A.chart j).continuousAt_symm ((A.chart j).map_source hj)
      rw [ContinuousAt, (A.chart j).left_inv hj] at hc
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (ht.and (hc.eventually (h₀ j)))
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε _ z hz using h z (ball_subset_ball hε.2.le hz)
    · exact .of_forall fun _ h => absurd h hj
  obtain ⟨δ, hδ, hδ₀⟩ := ((eventually_all.2 h₁).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ₀, fun φ hφ s => ?_⟩
  have h₂ (j : ι) (hj : x ∈ (A.chart j).source) :
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading s j) (A.chart j x) =
        ∫ t, φ.normed volume t • (if j = i then (1 : ℝ) else 0) •
          (A.triv j).continuousLinearMapAt ℝ ((A.chart j).symm (A.chart j x - t))
            (s ((A.chart j).symm (A.chart j x - t))) := by
    rw [convolution_def]
    congr 1 with t
    rw [ContinuousLinearMap.lsmul_apply]
    by_cases ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin n)) φ.rOut
    · obtain ⟨h₃, h₄⟩ := hδ j hj (A.chart j x - t) (ball_subset_ball hφ.le (by
        simpa [mem_ball, dist_eq_norm] using ht))
      rw [reading, indicator_of_mem h₃, Function.comp_apply, h₄]
    · have h₃ : φ.normed volume t = 0 := by
        rwa [← φ.support_normed_eq (μ := volume), Function.notMem_support] at ht
      rw [h₃, zero_smul, zero_smul]
  have hi : x ∈ tsupport (A.cutOff i) := subset_tsupport _ (by simp [hx.self_of_nhds])
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h).trans ?_
  · by_cases hxj : x ∈ tsupport (A.plateau j)
    · simp [h₂ j (A.tsupport_plateau j hxj).1, hj]
    · rw [image_eq_zero_of_notMem_tsupport hxj, zero_smul]
  · rw [A.plateau_apply_of_mem i hi, one_smul,
      h₂ i (A.tsupport_plateau i (A.tsupport_cutOff_subset i hi)).1]
    simp only [if_true, one_smul]

open scoped Classical in
/-- When the radius is small, the second cut-offs change nothing: a mollified piece, carried back to
the manifold, may as well be extended by `0` outside its chart. -/
theorem exists_mollify_eq_sum : ∃ δ > (0 : ℝ), ∀ φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)),
    φ.rOut < δ → ∀ (s : ∀ x, V x) (x : X), A.mollify φ s x =
      ∑ i, if x ∈ (A.chart i).source then (A.triv i).symmL ℝ x
        ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading s i) (A.chart i x))
      else 0 := by
  obtain ⟨δ, hδ, h⟩ := A.exists_plateau_eq_one
  refine ⟨δ, hδ, fun φ hφ s x => Finset.sum_congr rfl fun i _ => ?_⟩
  split_ifs with hx
  · by_cases h₀ : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading s i) (A.chart i x) = 0
    · rw [h₀, map_zero, smul_zero]
    · have h₁ := (h φ hφ s i _ h₀).2
      rw [(A.chart i).left_inv hx] at h₁
      rw [h₁, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (A.tsupport_plateau i h).1, zero_smul]

end Published5.Friedrichs.CutOffCharts
