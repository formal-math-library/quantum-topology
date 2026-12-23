import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# Straight segments in plane charts and their general position

Arbitrarily small translations, each in its own chart, bring finitely many straight segments of
plane charts into general position: any two cross transversally, in finitely many points, and no
three have a common point. A transversal crossing survives all small translations.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A straight segment in a plane chart. -/
structure Segment (o : ManifoldOrientation I F) where
  /-- The plane chart. -/
  chart : OpenPartialHomeomorph Plane F
  isPlaneChart : IsPlaneChart o chart
  /-- The point of parameter zero. -/
  start : Plane
  /-- The constant velocity. -/
  dir : Plane
  dir_ne : dir ≠ 0
  /-- The first parameter. -/
  lo : ℝ
  /-- The last parameter. -/
  hi : ℝ
  line_mem : ∀ s ∈ Icc lo hi, start + s • dir ∈ chart.source

namespace Segment

variable (S T : Segment o)

/-- The line through a segment. -/
def line (s : ℝ) : Plane := S.start + s • S.dir

/-- The point of a segment with a given parameter. -/
def point (s : ℝ) : F := S.chart (S.line s)

/-- The segment translated by a vector in its chart. -/
def shift (v : Plane) (h : ∀ s ∈ Icc S.lo S.hi, S.start + v + s • S.dir ∈ S.chart.source) :
    Segment o :=
  { S with start := S.start + v, line_mem := h }

/-- Translations by small vectors keep a segment in its chart. -/
theorem eventually_line_mem :
    ∀ᶠ v in 𝓝 0, ∀ s ∈ Icc S.lo S.hi, S.start + v + s • S.dir ∈ S.chart.source := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  refine (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds (S.chart.open_source.mem_nhds ?_)
  simpa using S.line_mem s hs

/-- The coordinates of the point of `T` with parameter `p.2`, in the chart of `S`, less the point
of `S` with parameter `p.1`: it vanishes at the meetings. -/
def crossMap (p : ℝ × ℝ) : Plane := S.chart.symm (T.point p.2) - S.line p.1

/-- The open set of parameters on which `crossMap` is smooth. -/
def crossDomain : Set (ℝ × ℝ) :=
  {p | T.line p.2 ∈ T.chart.source ∩ T.chart ⁻¹' S.chart.target}

theorem isOpen_crossDomain : IsOpen (S.crossDomain T) :=
  (T.chart.isOpen_inter_preimage S.chart.open_target).preimage (by unfold line; fun_prop)

theorem contDiffOn_crossMap : ContDiffOn ℝ ∞ (S.crossMap T) (S.crossDomain T) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.line p.2 := by unfold line; fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.line p.1 := by unfold line; fun_prop
  exact ((S.isPlaneChart.contDiffOn_symm_comp T.isPlaneChart.isPositivePatch).comp h1.contDiffOn fun
      p hp => hp).sub
    h2.contDiffOn

theorem hasStrictFDerivAt_crossMap {p : ℝ × ℝ} (hp : p ∈ S.crossDomain T) :
    HasStrictFDerivAt (S.crossMap T) (fderiv ℝ (S.crossMap T) p) p :=
  ((S.contDiffOn_crossMap T).contDiffAt ((S.isOpen_crossDomain T).mem_nhds hp)).hasStrictFDerivAt
    (by simp)

/-- The parameters of the meetings of two segments. -/
def meetings : Set (ℝ × ℝ) :=
  {p | p ∈ Icc S.lo S.hi ×ˢ Icc T.lo T.hi ∧ S.point p.1 = T.point p.2}

theorem mem_crossDomain {p : ℝ × ℝ} (hp : p ∈ S.meetings T) : p ∈ S.crossDomain T := by
  refine ⟨T.line_mem _ hp.1.2, ?_⟩
  show T.point p.2 ∈ S.chart.target
  exact hp.2 ▸ S.chart.map_source (S.line_mem _ hp.1.1)

theorem crossMap_eq_zero {p : ℝ × ℝ} (hp : p ∈ S.meetings T) : S.crossMap T p = 0 := by
  rw [crossMap, ← hp.2, point]
  exact sub_eq_zero.2 (S.chart.left_inv (S.line_mem _ hp.1.1))

/-- The segment `T` crosses `S` transversally. -/
def IsTransverseTo : Prop :=
  ∀ p ∈ S.meetings T, Surjective (fderiv ℝ (S.crossMap T) p)

/-- Transversal segments in a Hausdorff surface meet in finitely many points. -/
theorem finite_meetings [T2Space F] (h : S.IsTransverseTo T) : (S.meetings T).Finite := by
  have hK : IsCompact (Icc S.lo S.hi ×ˢ Icc T.lo T.hi) := isCompact_Icc.prod isCompact_Icc
  have hc : ∀ U : Segment o, ContinuousOn U.point (Icc U.lo U.hi) := fun U =>
    U.chart.continuousOn.comp (by unfold line; fun_prop) fun s hs => U.line_mem s hs
  have hclosed : IsCompact (S.meetings T) := by
    have h2 : ContinuousOn (fun p : ℝ × ℝ => (S.point p.1, T.point p.2))
        (Icc S.lo S.hi ×ˢ Icc T.lo T.hi) :=
      ((hc S).comp continuousOn_fst fun p hp => hp.1).prodMk
        ((hc T).comp continuousOn_snd fun p hp => hp.2)
    exact hK.of_isClosed_subset (h2.preimage_isClosed_of_isClosed hK.isClosed isClosed_diagonal)
      fun p hp => hp.1
  refine hclosed.finite (isDiscrete_iff_nhdsWithin.2 fun p hp => ?_)
  have hbij : Bijective (fderiv ℝ (S.crossMap T) p) := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (S.crossMap T) p).toLinearMap) (by simp)).2 (h p hp), h p hp⟩
  let A : (ℝ × ℝ) ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective (fderiv ℝ (S.crossMap T) p).toLinearMap hbij).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt (S.crossMap T) (A : (ℝ × ℝ) →L[ℝ] Plane) p :=
    S.hasStrictFDerivAt_crossMap T (S.mem_crossDomain T hp)
  refine le_antisymm (fun s hs => ?_) (le_inf (pure_le_nhds _) (le_principal_iff.2 hp))
  rw [mem_pure] at hs
  filter_upwards [nhdsWithin_le_nhds hA.eventually_left_inverse, self_mem_nhdsWithin] with q hq hq'
  rw [S.crossMap_eq_zero T hq', ← S.crossMap_eq_zero T hp, hA.localInverse_apply_image] at hq
  exact hq ▸ hs

/-- A transversal crossing survives small translations of both segments. -/
theorem eventually_exists_meeting {p : ℝ × ℝ} (hp : p ∈ S.meetings T)
    (hsurj : Surjective (fderiv ℝ (S.crossMap T) p))
    (hint : p ∈ Ioo S.lo S.hi ×ˢ Ioo T.lo T.hi) :
    ∀ᶠ u : Plane × Plane in 𝓝 0, ∃ q ∈ Ioo S.lo S.hi ×ˢ Ioo T.lo T.hi,
      S.chart (S.start + u.1 + q.1 • S.dir) = T.chart (T.start + u.2 + q.2 • T.dir) := by
  set G : (ℝ × ℝ) × Plane × Plane → Plane := fun x =>
    S.chart.symm (T.chart (T.start + x.2.2 + x.1.2 • T.dir)) -
      (S.start + x.2.1 + x.1.1 • S.dir) with hG
  have hline : T.start + ((p, (0 : Plane × Plane)).2.2) + p.2 • T.dir = T.line p.2 := by simp [line]
  have hmem := S.mem_crossDomain T hp
  have hGat : ContDiffAt ℝ ∞ G (p, 0) := by
    refine ContDiffAt.sub ?_ (by fun_prop)
    refine ((S.isPlaneChart.contDiffOn_symm_comp T.isPlaneChart.isPositivePatch).contDiffAt
      ((T.chart.isOpen_inter_preimage S.chart.open_target).mem_nhds ?_)).comp
        (g := S.chart.symm ∘ T.chart) (p, (0 : Plane × Plane)) (by fun_prop)
    rw [hline]
    exact hmem
  have hG' := hGat.hasStrictFDerivAt (by simp)
  set A := fderiv ℝ G (p, 0) with hA
  have hrestr : A.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Plane × Plane)) =
      fderiv ℝ (S.crossMap T) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q, (0 : Plane × Plane)))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Plane × Plane)) p :=
      hasFDerivAt_prodMk_left p 0
    have h2 := (hG'.hasFDerivAt.comp p h1).fderiv
    rw [← h2]
    congr 1
    funext q
    simp [hG, crossMap, point, line]
  have hΦ : HasStrictFDerivAt (fun x : (ℝ × ℝ) × Plane × Plane => (G x, x.2))
      (A.prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Plane × Plane))) (p, 0) :=
    hG'.prodMk (hasStrictFDerivAt_snd)
  have hsurjΦ : (A.prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Plane × Plane))).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨q, hq⟩ := hsurj (y.1 - A (0, y.2))
    refine ⟨(q, y.2), Prod.ext ?_ rfl⟩
    show A (q, y.2) = y.1
    rw [show ((q, y.2) : (ℝ × ℝ) × Plane × Plane) = (q, 0) + (0, y.2) by simp, map_add]
    have : A (q, 0) = fderiv ℝ (S.crossMap T) p q := by rw [← hrestr]; rfl
    rw [this, hq, sub_add_cancel]
  have hval : G (p, 0) = 0 := by
    have := S.crossMap_eq_zero T hp
    simpa [hG, crossMap, point, line] using this
  have hgood : ∀ᶠ x : (ℝ × ℝ) × Plane × Plane in 𝓝 (p, 0),
      x.1 ∈ Ioo S.lo S.hi ×ˢ Ioo T.lo T.hi ∧ S.start + x.2.1 + x.1.1 • S.dir ∈ S.chart.source ∧
        T.chart (T.start + x.2.2 + x.1.2 • T.dir) ∈ S.chart.target := by
    refine Eventually.and (continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hint)) (Eventually.and ?_ ?_)
    · refine (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds
        (S.chart.open_source.mem_nhds ?_)
      simpa using S.line_mem _ hp.1.1
    · have hc : Continuous fun x : (ℝ × ℝ) × Plane × Plane => T.start + x.2.2 + x.1.2 • T.dir := by
        fun_prop
      have := hc.continuousAt.preimage_mem_nhds
        ((T.chart.isOpen_inter_preimage S.chart.open_target).mem_nhds
          (x := T.start + ((p, (0 : Plane × Plane)).2.2) + p.2 • T.dir) (by rw [hline]; exact hmem))
      exact mem_of_superset this fun x hx => hx.2
  have himage := image_mem_map hgood (m := fun x : (ℝ × ℝ) × Plane × Plane => (G x, x.2))
  rw [hΦ.map_nhds_eq_of_surj hsurjΦ, hval] at himage
  have hu : ContinuousAt (fun u : Plane × Plane => ((0 : Plane), u)) 0 := by fun_prop
  filter_upwards [hu.preimage_mem_nhds himage] with u hu
  obtain ⟨⟨q, u'⟩, ⟨hq, hqS, hqT⟩, heq⟩ := hu
  obtain ⟨h0, rfl⟩ : G (q, u') = 0 ∧ u' = u := by simpa using heq
  refine ⟨q, hq, ?_⟩
  simp only [hG, sub_eq_zero] at h0
  rw [← h0, S.chart.right_inv hqT]

end Segment

/-- Finitely many segments come into general position by translations in a given neighbourhood
of zero: later segments are transversal to earlier ones and no three have a common point. -/
theorem exists_generalPosition [T2Space F] {n : ℕ} (S : Fin n → Segment o) {U : Set Plane}
    (hU : U ∈ 𝓝 0) :
    ∃ (v : Fin n → Plane) (h : ∀ i, ∀ s ∈ Icc (S i).lo (S i).hi,
        (S i).start + v i + s • (S i).dir ∈ (S i).chart.source),
      (∀ i, v i ∈ U) ∧
      (∀ i j, i < j → ((S j).shift (v j) (h j)).IsTransverseTo ((S i).shift (v i) (h i))) ∧
      ∀ i j k, i < j → j < k → ∀ r s t,
        (r, s) ∈ ((S j).shift (v j) (h j)).meetings ((S i).shift (v i) (h i)) →
        t ∈ Icc (S k).lo (S k).hi →
        ((S k).shift (v k) (h k)).point t ≠ ((S j).shift (v j) (h j)).point r := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v, h, hvU, htr, htri⟩ := ih fun i => S i.castSucc
    set T : Fin n → Segment o := fun i => (S i.castSucc).shift (v i) (h i) with hT
    set L := S (Fin.last n) with hL
    let μ : MeasureTheory.Measure Plane := MeasureTheory.volume
    set B₁ : Set Plane := ⋃ i, L.crossMap (T i) ''
      {p | p ∈ L.crossDomain (T i) ∧ ¬Surjective (fderiv ℝ (L.crossMap (T i)) p)}
    set B₂ : Set Plane := ⋃ i, ⋃ j, ⋃ (_ : i < j), ⋃ q ∈ (T j).meetings (T i),
      range fun t : ℝ => L.chart.symm ((T j).point q.1) - L.line t
    have hB : μ (B₁ ∪ B₂) = 0 := by
      refine MeasureTheory.measure_union_null (MeasureTheory.measure_iUnion_null fun i => ?_)
        (MeasureTheory.measure_iUnion_null fun i => MeasureTheory.measure_iUnion_null fun j =>
          MeasureTheory.measure_iUnion_null fun hij => ?_)
      · exact null_image_of_not_surjective μ (by simp) _
          (fun p hp => (L.hasStrictFDerivAt_crossMap (T i) hp.1).differentiableAt)
          fun p hp => hp.2
      · refine (MeasureTheory.measure_biUnion_null_iff
          ((T j).finite_meetings (T i) (htr i j hij)).countable).2 fun q _ => ?_
        rw [← image_univ]
        exact null_image_of_finrank_lt μ (by simp) _
          fun t _ => by unfold Segment.line; fun_prop
    obtain ⟨w, hw, hwB⟩ := exists_mem_notMem_of_null μ isOpen_interior
      (⟨0, mem_interior_iff_mem_nhds.2 (inter_mem hU L.eventually_line_mem)⟩ :
        (interior (U ∩ {w | ∀ s ∈ Icc L.lo L.hi,
          L.start + w + s • L.dir ∈ L.chart.source})).Nonempty) hB
    obtain ⟨hwU, hwL⟩ := interior_subset hw
    refine ⟨Fin.lastCases w v, Fin.lastCases (by simpa using hwL) (fun i => by simpa using h i),
      Fin.lastCases (by simpa using hwU) (fun i => by simpa using hvU i), ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (Fin.le_last j).not_gt
      | cast i =>
        induction j using Fin.lastCases with
        | cast j => simpa using htr i j (by simpa using hij)
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro p hp
          have hsub : (L.shift w hwL).crossMap (T i) = fun q => L.crossMap (T i) q - w := by
            funext q
            simp only [Segment.crossMap, Segment.line, Segment.shift]
            abel
          have hdom : p ∈ L.crossDomain (T i) := (L.shift w hwL).mem_crossDomain (T i) hp
          show Surjective (fderiv ℝ ((L.shift w hwL).crossMap (T i)) p)
          rw [hsub, fderiv_sub_const]
          by_contra hns
          refine hwB (Or.inl (mem_iUnion.2 ⟨i, p, ⟨hdom, hns⟩, ?_⟩))
          have := (L.shift w hwL).crossMap_eq_zero (T i) hp
          rw [hsub] at this
          exact sub_eq_zero.1 this
    · intro i j k hij hjk r s t hrs ht
      induction j using Fin.lastCases with
      | last => exact absurd hjk (Fin.le_last k).not_gt
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (Fin.le_last _).not_gt
        | cast i =>
          simp only [Fin.lastCases_castSucc] at hrs ⊢
          have hij' : i < j := by simpa using hij
          induction k using Fin.lastCases with
          | cast k =>
            simp only [Fin.lastCases_castSucc]
            exact htri i j k hij' (by simpa using hjk) r s t hrs ht
          | last =>
            simp only [Fin.lastCases_last]
            intro heq
            refine hwB (Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij',
              mem_iUnion₂.2 ⟨(r, s), hrs, t, ?_⟩⟩⟩⟩))
            have hline : (L.shift w hwL).line t ∈ L.chart.source := hwL t ht
            have heq' : L.chart ((L.shift w hwL).line t) = (T j).point r := heq
            show L.chart.symm ((T j).point r) - L.line t = w
            rw [← heq', L.chart.left_inv hline]
            simp only [Segment.line, Segment.shift]
            abel

end Canon.Skein.BandModel
