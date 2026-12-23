import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ChartChange
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ColumnShrink
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorTriples
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowChange
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Skein triples adapted to the bundle

A local model in a chart over an open part of the surface is moved, for every link that agrees
with it outside the chart, to one in a window within that part with nothing of the rest of the link
over it but the straight arms of the model: the chart is changed to a window, a translation moves
the centre off the shadow of the rest, and the model is shrunk into a column over a small square.
All this rests outside the part.
-/

noncomputable section

open Set Filter Bundle Function Topology Module MeasureTheory
open scoped Manifold ContDiff NNReal

namespace Canon.Skein

/-- A point of the axes is in the cube when it is nearer than one to the origin. -/
lemma planeSq_le_sq_of_box {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ axesModel) :
    p ∈ modelBox ↔ planeSq p < 1 := by
  obtain ⟨h, h2⟩ := hp
  unfold planeSq
  constructor
  · intro hb
    rcases mul_eq_zero.1 h with h0 | h0 <;> rw [h0]
    · simpa using (sq_lt_one_iff_abs_lt_one _).2 (hb 1)
    · simpa using (sq_lt_one_iff_abs_lt_one _).2 (hb 0)
  · intro hs i
    fin_cases i
    · exact (sq_lt_one_iff_abs_lt_one (p 0)).1 (by linarith [sq_nonneg (p 1)])
    · exact (sq_lt_one_iff_abs_lt_one (p 1)).1 (by linarith [sq_nonneg (p 0)])
    · simp [h2]

/-- A stretch keeps the axes. -/
lemma hscale_mem_axesModel {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    hscale c p ∈ axesModel ↔ p ∈ axesModel := by
  simp [axesModel, hc.ne']

/-- The crossing has the axes as arms. -/
lemma isArmedModel_crossingModel : IsArmedModel crossingModel axesModel := by
  refine ⟨?_, fun p hp => ?_, fun p h => h.2, fun p h => planeSq_le_sq_of_box h,
    fun c hc => hscale_mem_axesModel hc⟩
  · rintro p (⟨-, h⟩ | ⟨-, h⟩) <;> rw [h]
    · rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le (p 0 ^ 2)]
    · simp
  · unfold planeSq at hp
    simp only [crossingModel, axesModel, mem_union, mem_ofPred_eq, mul_eq_zero]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [bend_eq_zero (by rw [h1] at hp; linarith)] at h2
        exact ⟨.inr h1, h2⟩
      · exact ⟨.inl h1, h2⟩
    · rintro ⟨h | h, h2⟩
      · exact .inr ⟨h, h2⟩
      · exact .inl ⟨h, by rw [h2, bend_eq_zero (by rw [h] at hp; linarith)]⟩

/-- Away from the centre a smoothing consists of the axes. -/
lemma mul_eq_bend_iff {x y ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : 16 / 25 ≤ x ^ 2 + y ^ 2) :
    x * y = ε * bend ((x - ε * y) ^ 2) ↔ x * y = 0 := by
  constructor
  · intro e
    have hb := bend_nonneg ((x - ε * y) ^ 2)
    have hb' := bend_le ((x - ε * y) ^ 2)
    rw [e, bend_eq_zero (by
      rcases hε with rfl | rfl <;> nlinarith), mul_zero]
  · intro e
    rw [e, bend_eq_zero (by rcases hε with rfl | rfl <;> nlinarith), mul_zero]

/-- A point in the horizontal plane is in the slab of the models. -/
lemma abs_smoothing_height {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0) : |p 2| ≤ 1 / 4 := by
  simp [h]

/-- The A-smoothing has the axes as arms. -/
lemma isArmedModel_smoothingModelA : IsArmedModel smoothingModelA axesModel := by
  refine ⟨fun p h => abs_smoothing_height h.2, fun p hp => ?_, fun p h => h.2,
    fun p h => planeSq_le_sq_of_box h, fun c hc => hscale_mem_axesModel hc⟩
  have := mul_eq_bend_iff (x := p 0) (y := p 1) (ε := -1) (.inr rfl) hp
  simp only [neg_one_mul, sub_neg_eq_add] at this
  simp only [smoothingModelA, axesModel, mem_ofPred_eq, this]

/-- The B-smoothing has the axes as arms. -/
lemma isArmedModel_smoothingModelB : IsArmedModel smoothingModelB axesModel := by
  refine ⟨fun p h => abs_smoothing_height h.2, fun p hp => ?_, fun p h => h.2,
    fun p h => planeSq_le_sq_of_box h, fun c hc => hscale_mem_axesModel hc⟩
  have := mul_eq_bend_iff (x := p 0) (y := p 1) (ε := 1) (.inl rfl) hp
  simp only [one_mul] at this
  simp only [smoothingModelB, axesModel, mem_ofPred_eq, this]

/-- The empty model has no arms. -/
lemma isArmedModel_empty : IsArmedModel ∅ (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  ⟨fun _ h => h.elim, fun _ _ => Iff.rfl, fun _ h => h.elim, fun _ h => h.elim,
    fun _ _ _ => Iff.rfl⟩

/-- The trivial circle has no arms. -/
lemma isArmedModel_unknotModel : IsArmedModel unknotModel ∅ := by
  refine ⟨fun p h => abs_smoothing_height h.2, fun p hp => iff_of_false (fun h => ?_) (fun h => h),
    fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ => Iff.rfl⟩
  unfold planeSq at hp
  linarith [h.1]

/-- The profile of the translation in a horizontal coordinate. -/
def moveRadial (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)

/-- The profile of the translation in the vertical coordinate. -/
def moveHeight (z : ℝ) : ℝ := Real.smoothTransition ((9 / 16 - z ^ 2) / (5 / 16))

/-- The weight with which a point follows a horizontal translation. -/
def moveWeight (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  moveRadial (q 0) * moveRadial (q 1) * moveHeight (q 2)

/-- The weight of the translation is smooth. -/
lemma contDiff_moveWeight : ContDiff ℝ ∞ moveWeight := by
  have h := Real.smoothTransition.contDiff (n := ⊤)
  have hq : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i => by
    fun_prop
  unfold moveWeight moveRadial moveHeight
  exact ((h.comp ((contDiff_const.sub ((hq 0).pow 2)).div_const _)).mul
    (h.comp ((contDiff_const.sub ((hq 1).pow 2)).div_const _))).mul
    (h.comp ((contDiff_const.sub ((hq 2).pow 2)).div_const _))

/-- The half cube follows a translation entirely. -/
lemma moveWeight_eq_one {q : EuclideanSpace ℝ (Fin 3)} (h : q ∈ lowBox) :
    moveWeight q = 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  have hr : ∀ x : ℝ, |x| < 1 → moveRadial x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]; linarith [(sq_lt_one_iff_abs_lt_one x).2 hx])
  rw [moveWeight, hr _ h0, hr _ h1, moveHeight, Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs (q 2), abs_nonneg (q 2)])]
  norm_num

/-- A point of the vertical axis that follows entirely lies in the cube. -/
lemma mem_modelBox_of_moveWeight_eq_one {q : EuclideanSpace ℝ (Fin 3)} (h : moveWeight q = 1)
    (h0 : q 0 = 0) (h1 : q 1 = 0) : q ∈ modelBox := by
  have hr : moveRadial 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [moveWeight, h0, h1, hr, one_mul, one_mul, moveHeight,
    Real.smoothTransition.eq_one_iff_one_le, le_div_iff₀ (by norm_num)] at h
  intro i
  fin_cases i
  · simp [h0]
  · simp [h1]
  · exact (sq_lt_one_iff_abs_lt_one (q 2)).1 (by linarith)

/-- The translation is supported in a box. -/
lemma moveWeight_eq_zero {q : EuclideanSpace ℝ (Fin 3)}
    (h : 4 ≤ q 0 ^ 2 ∨ 4 ≤ q 1 ^ 2 ∨ 9 / 16 ≤ q 2 ^ 2) : moveWeight q = 0 := by
  rcases h with h | h | h <;> simp only [moveWeight, moveRadial, moveHeight] <;>
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by norm_num))] <;> simp

/-- A short horizontal translation of the half cube is the end of a supported diffeotopy. -/
lemma exists_isSupportedDiffeotopic_move : ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < ε →
    IsSupportedDiffeotopic fun q => q + moveWeight q • v := by
  have hc : HasCompactSupport moveWeight := by
    refine HasCompactSupport.intro (K := Metric.closedBall 0 3) (isCompact_closedBall _ _)
      fun q hq => moveWeight_eq_zero ?_
    by_contra hh
    simp only [not_or, not_le] at hh
    refine hq ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hh.2.2]
  obtain ⟨B, hB⟩ :=
    (contDiff_moveWeight.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨1 / (2 * (B + 1)), by positivity, fun v hv => isSupportedDiffeotopic_add
    (contDiff_moveWeight.smul contDiff_const) (fun q => ?_) hc.smul_right⟩
  have hd : HasFDerivAt (fun q => moveWeight q • v) ((fderiv ℝ moveWeight q).smulRight v) q :=
    ((contDiff_moveWeight.differentiable (by simp)) q).hasFDerivAt.smul_const v
  rw [hd.fderiv, ← NNReal.coe_le_coe, coe_nnnorm, ContinuousLinearMap.norm_smulRight_apply]
  rw [lt_div_iff₀ (by positivity)] at hv
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (hB q) (norm_nonneg v), norm_nonneg v]

end Canon.Skein

namespace Canon.FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {T : Set (EuclideanSpace ℝ (Fin 3))}

/-- A horizontal translation of the plane is a change of coordinates. -/
lemma isCoordChange_translate (v : ℝ × ℝ) :
    IsCoordChange ![(v.1 + ·), (v.2 + ·), id] := by
  refine ⟨fun i => ?_, fun i x => ?_, surjective_id⟩
  · fin_cases i
    exacts [contDiff_const.add contDiff_id, contDiff_const.add contDiff_id, contDiff_id]
  · fin_cases i <;> simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Arbitrarily short translations move the centre of a window off the shadow of a link outside
the cube: the rest is moved by one map, and every model moves with the window. -/
theorem exists_translate_avoiding (W : FibreWindow I o p) {K : Set (TangentBundle J M)}
    {L₀ : FramedLink J M} {S₀ : Set (EuclideanSpace ℝ (Fin 3))} (h₀ : AgreesWith W.space K S₀ L₀) :
    ∃ (W' : FibreWindow I o p) (K' : Set (TangentBundle J M)),
      range W'.space ⊆ range W.space ∧ Disjoint (TotalSpace.proj '' K') (W'.space '' lowBox) ∧
      (∀ y ∈ TotalSpace.proj '' K', p y ≠ W'.base 0) ∧
      TotalSpace.proj '' K' ⊆ TotalSpace.proj '' K ∪ range W.space ∧
      ∀ S, IsArmedModel S T → ∀ L : FramedLink J M, AgreesWith W.space K S L →
        ∃ L' : FramedLink J M, L.IsPinnedStep id (range W.space) L' ∧
          L'.support = K' ∪ localPiece W'.space S := by
  obtain ⟨ε, hε, hmove⟩ := exists_isSupportedDiffeotopic_move
  let φ := W.space
  have hφ := W.isPositiveEmbedding
  have hb := hφ.bijective_mfderiv
  -- the translations to be avoided
  set x : Fin L₀.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i t => invFun φ (L₀.curve i t) with hx
  set s : Fin L₀.numComponents → Set ℝ :=
    fun i => {t | L₀.curve i t ∈ range φ ∧ moveWeight (x i t) ≠ 1}
  set B : Set (ℝ × ℝ) :=
    ⋃ i, (fun t => (1 - moveWeight (x i t))⁻¹ • planeProj (x i t)) '' s i
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hB : (volume : Measure (ℝ × ℝ)) B = 0 := by
    refine measure_iUnion_null fun i => null_image_of_finrank_lt _
      (by rw [finrank_prod, finrank_self]; norm_num) _ fun t ht => ?_
    obtain ⟨⟨q, hq⟩, hne⟩ := ht
    have hinv := contMDiffAt_invFun hφ.2.1 hφ.1 (hb q)
    rw [show W.space q = L₀.curve i t from hq] at hinv
    have hxd : DifferentiableAt ℝ (x i) t :=
      (contMDiffAt_iff_contDiffAt.1 (hinv.comp t (L₀.contMDiff_curve i t))).differentiableAt
        (by simp)
    exact (((contDiff_moveWeight.differentiable (by simp) _).comp t hxd).const_sub 1).inv
      (sub_ne_zero.2 (Ne.symm hne)) |>.smul
        ((contDiff_planeProj.differentiable (by simp) _).comp t hxd)
  obtain ⟨v, hv, hvB⟩ := exists_mem_notMem_of_null (volume : Measure (ℝ × ℝ))
    (U := Metric.ball 0 (ε / 2)) Metric.isOpen_ball ⟨0, Metric.mem_ball_self (half_pos hε)⟩ hB
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v.1, v.2, 0] with hw
  have hwn : ‖w‖ < ε := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [Real.norm_eq_abs] at hv1 hv2
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
    simp only [hw, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2]
  obtain ⟨g, C, hC, hg, hgC, hg0, hg1, hinj, himm⟩ := hmove w hwn
  set W' := W.reparam (isCoordChange_translate v)
  have hcoord : ∀ q, coordMap ![(v.1 + ·), (v.2 + ·), id] q = q + w := fun q => by
    ext i; fin_cases i <;> simp [hw, add_comm]
  have hG : ∀ q, g 1 q = q + moveWeight q • w := fun q => congrFun hg1 q
  have hGhalf : ∀ q ∈ lowBox, g 1 q = q + w := fun q hq => by
    rw [hG, moveWeight_eq_one hq, one_smul]
  set Kout := {a ∈ K | a.proj ∉ range φ}
  set P := tangentMap (𝓡 3) J φ ⁻¹' K
  have hPK : K = Kout ∪ tangentMap (𝓡 3) J φ '' P := by
    refine Subset.antisymm (fun a ha => ?_)
      (union_subset (sep_subset _ _) (image_preimage_subset _ _))
    by_cases har : a.proj ∈ range φ
    · obtain ⟨q, hq⟩ := har
      obtain ⟨b, u⟩ := a
      obtain rfl : φ q = b := hq
      obtain ⟨u', hu'⟩ := (hb q).2 u
      refine .inr ⟨⟨q, u'⟩, ?_, Bundle.TotalSpace.ext rfl (heq_of_eq hu')⟩
      show tangentMap (𝓡 3) J φ ⟨q, u'⟩ ∈ K
      rwa [show tangentMap (𝓡 3) J φ ⟨q, u'⟩ = ⟨φ q, u⟩ from
        Bundle.TotalSpace.ext rfl (heq_of_eq hu')]
    · exact .inl ⟨ha, har⟩
  refine ⟨W', Kout ∪ tangentMap (𝓡 3) J φ '' (tangentMap (𝓡 3) (𝓡 3) (g 1) '' P),
    range_subset_iff.2 fun q => ⟨_, rfl⟩, ?_, ?_, ?_, fun S hS L hL => ?_⟩
  · rw [Set.disjoint_left]
    rintro y ⟨a, ha | ⟨_, ⟨b, hbP, rfl⟩, rfl⟩, rfl⟩ ⟨u, hu, hue⟩
    · exact ha.2 ⟨_, hue⟩
    · have he : φ (g 1 u) = φ (g 1 b.proj) := by
        rw [hGhalf u hu, ← hcoord]; exact hue
      exact Set.disjoint_left.1 h₀.1 ⟨_, hbP, rfl⟩
        ⟨u, lowBox_subset_modelBox hu, congrArg φ (hinj 1 (hφ.1.injective he))⟩
  · rintro y ⟨a, ha | ⟨_, ⟨b, hbP, rfl⟩, rfl⟩, rfl⟩ hy
    · exact ha.2 (W.range_space.symm.subset ⟨_, hy.symm⟩)
    · have e : planeProj (g 1 b.proj) = v := by
        refine W.planeProj_eq (hy.trans ?_)
        simp [W', reparam_base]
      rw [hG] at e
      have hline : (1 - moveWeight b.proj) • v = planeProj b.proj := by
        obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
        simp [planeProj, hw] at e0 e1
        simp [planeProj, Prod.ext_iff]
        constructor <;> linarith
      have hbK : φ b.proj ∈ TotalSpace.proj '' K := ⟨_, hbP, rfl⟩
      by_cases h1 : moveWeight b.proj = 1
      · rw [h1, sub_self, zero_smul] at hline
        obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hline.symm
        exact Set.disjoint_left.1 h₀.1 hbK
          ⟨_, mem_modelBox_of_moveWeight_eq_one h1 e0 e1, rfl⟩
      · have him : φ b.proj ∈ L₀.image := by
          rw [FramedLink.image, h₀.2, image_union]; exact .inl hbK
        obtain ⟨i, t, hit⟩ := FramedLink.mem_image.1 him
        have hxt : x i t = b.proj := by
          rw [hx]
          show invFun φ (L₀.band i t).proj = _
          rw [hit, leftInverse_invFun hφ.1.injective]
        refine hvB (mem_iUnion.2 ⟨i, t, ⟨⟨_, hit.symm⟩, by rwa [hxt]⟩, ?_⟩)
        show (1 - moveWeight (x i t))⁻¹ • planeProj (x i t) = v
        rw [hxt, ← hline, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm h1))]
  · rintro y ⟨a, ha | ⟨b, -, rfl⟩, rfl⟩
    · exact .inl ⟨a, ha.1, rfl⟩
    · exact .inr (mem_range_self _)
  · obtain ⟨L', hiso, hsupp⟩ := FramedLink.exists_isPinnedStep_extendById hφ.2.1 hφ.1 hb hg hC hgC
      hg0 hinj himm L (K := Kout)
      (P := P ∪ (fun q => (⟨q, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ''
        (S ∩ modelBox))
      (fun a ha hac => ha.2 (image_subset_range _ _ hac))
      (by rw [hL.2, image_union, image_image, ← union_assoc, ← hPK]; rfl)
    refine ⟨L', hiso, ?_⟩
    rw [hsupp, image_union, image_union, ← union_assoc]
    simp only [localPiece, image_image]
    refine congrArg _ (image_congr fun q hq => ?_)
    have hqh : q ∈ lowBox :=
      ⟨hq.2 0, hq.2 1, lt_of_le_of_lt (hS.flat q hq.1) (by norm_num)⟩
    rw [W.tangentMap_reparam (isCoordChange_translate v) rfl q, hcoord]
    refine congrArg _ (Bundle.TotalSpace.ext (hGhalf q hqh) (heq_of_eq ?_))
    show mfderiv (𝓡 3) (𝓡 3) (g 1) q vertical = vertical
    have hev : g 1 =ᶠ[𝓝 q] fun u => u + w := by
      have hopen : IsOpen lowBox := by
        have hc : ∀ i : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => |u i| := fun i =>
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs
        exact (isOpen_lt (hc 0) continuous_const).inter
          ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))
      exact eventually_of_mem (hopen.mem_nhds hqh) hGhalf
    rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rfl

variable [T2Space F]

/-- A horizontal squash into the square of side `6 c`. -/
lemma isCoordChange_squash {c : ℝ} (hc : 0 < c) :
    IsCoordChange ![(c * Torus.squash ·), (c * Torus.squash ·), id] := by
  refine ⟨fun i => ?_, fun i x => ?_, surjective_id⟩
  · fin_cases i
    exacts [contDiff_const.mul Torus.contDiff_squash, contDiff_const.mul Torus.contDiff_squash,
      contDiff_id]
  · have h : 0 < deriv (fun x => c * Torus.squash x) x := by
      rw [deriv_const_mul _ (Torus.contDiff_squash.differentiable (by simp) x)]
      exact mul_pos hc (Torus.deriv_squash_pos x)
    fin_cases i
    exacts [h, h, by simp]

/-- A model in a chart over an open part of the surface becomes, by one step of isotopy of every
link at rest outside that part and one change of the rest, a model in a window within the part over
which the rest consists of the straight arms only. -/
theorem exists_window_agreesWith (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    {U : Set F} (hU : IsOpen U) (hφU : range φ ⊆ p ⁻¹' U)
    (hT : ∀ f : ℝ → ℝ, Injective f → f 0 = 0 → ∀ q : EuclideanSpace ℝ (Fin 3),
      !₂[f (q 0), f (q 1), q 2] ∈ T ↔ q ∈ T)
    {K : Set (TangentBundle J M)} {L₀ : FramedLink J M} {S₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₀ : IsArmedModel S₀ T) (h₀ : AgreesWith φ K S₀ L₀) :
    ∃ (W : FibreWindow I o p) (K' : Set (TangentBundle J M)), range W.base ⊆ U ∧
      (∀ q, W.space q ∈ TotalSpace.proj '' K' ↔ q ∈ T ∧ q ∉ modelBox) ∧
      TotalSpace.proj '' K' ⊆ TotalSpace.proj '' K ∪ J.interior M ∧
      ∀ S, IsArmedModel S T → ∀ L : FramedLink J M, AgreesWith φ K S L →
        ∃ L' : FramedLink J M, L.IsPinnedStep p U L' ∧
          AgreesWith W.space K' S L' := by
  have hp : ContMDiff J I ∞ p := hps.1
  -- a window at the centre of the chart
  obtain ⟨W₀, hW₀, hW₀U⟩ := exists_fibreWindow hE o hps
    (isInteriorPoint_proj_of_isPositiveEmbedding hps hφ 0)
    (hU.mem_nhds (hφU (mem_range_self 0)))
  obtain ⟨q₀, hq₀, -⟩ := W₀.exists_space_eq (y := φ 0) ⟨0, hW₀⟩
  have hlift : IsCoordChange ![id, id, (q₀ 2 + ·)] := by
    refine ⟨fun i => ?_, fun i x => ?_, fun z => ⟨z - q₀ 2, by simp⟩⟩
    · fin_cases i
      exacts [contDiff_id, contDiff_id, contDiff_const.add contDiff_id]
    · fin_cases i <;> simp
  set W₁ := W₀.reparam hlift
  have hW₁0 : φ 0 = W₁.space 0 := by
    have hq : planeProj q₀ = 0 := W₀.planeProj_eq (by rw [hq₀]; exact hW₀.symm)
    rw [← hq₀, reparam_space]
    refine congrArg _ ?_
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hq
    ext i
    fin_cases i
    · simpa [planeProj] using h0
    · simpa [planeProj] using h1
    · simp
  obtain ⟨δ, ⟨-, f, hfproj, hf⟩, hδ⟩ := ((exists_isPinnedStep_agreesWith_chart hφ
    W₁.isPositiveEmbedding hW₁0).and self_mem_nhdsWithin).exists
  have hscaled : IsCoordChange fun _ x => δ * x :=
    ⟨fun _ => contDiff_const.mul contDiff_id, fun _ x => by simpa using (mem_Ioi.1 hδ),
      fun z => ⟨z / δ, mul_div_cancel₀ z (mem_Ioi.1 hδ).ne'⟩⟩
  set W₂ := W₁.reparam hscaled
  have hW₂ : W₂.space = fun q => W₁.space (δ • q) := funext fun q => congrArg W₁.space
    (PiLp.ext fun i => by simp)
  obtain ⟨L₀', -, h₀'⟩ := hf K S₀ L₀ h₀
  rw [← hW₂] at h₀'
  -- off the shadow of the rest
  obtain ⟨W₃, K₁, hW₃, hK₁half, hK₁0, hK₁sub, hK₁⟩ := W₂.exists_translate_avoiding (T := T) h₀'
  obtain ⟨L₁, -, hL₁⟩ := hK₁ S₀ hS₀ L₀' h₀'
  set Q := L₁.image \ W₃.space '' lowBox
  have hQ : TotalSpace.proj '' K₁ = Q := by
    refine Subset.antisymm (fun y hy => ⟨?_, Set.disjoint_left.1 hK₁half hy⟩) ?_
    · rw [FramedLink.image, hL₁, image_union]; exact .inl hy
    · rintro y ⟨hy, hy'⟩
      rw [FramedLink.image, hL₁, image_union] at hy
      rcases hy with hy | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      · exact hy
      · exact absurd ⟨q, ⟨hq.2 0, hq.2 1, lt_of_le_of_lt (hS₀.flat q hq.1) (by norm_num)⟩, rfl⟩ hy'
  have hopen : IsOpen (W₃.space '' lowBox) := by
    refine W₃.isPositiveEmbedding.1.isOpenMap _ ?_
    have hc : ∀ i : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => |u i| := fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs
    exact (isOpen_lt (hc 0) continuous_const).inter
      ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))
  have hQc : IsClosed (p '' Q) := ((L₁.isCompact_image.diff hopen).image hp.continuous).isClosed
  obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1
    (hQc.isOpen_compl.preimage W₃.isSurfaceWindow.1.continuous) 0 (by
      rintro ⟨y, hy, hye⟩
      exact hK₁0 y (hQ ▸ hy) hye)
  set c := min (r / 3) (1 / 4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  have hcr : 3 * c ≤ r := by linarith [min_le_left (r / 3) (1 / 4 : ℝ)]
  set D : Fin 3 → ℝ → ℝ := ![(c * Torus.squash ·), (c * Torus.squash ·), id]
  set W₄ := W₃.reparam (isCoordChange_squash hc)
  have hsq : ∀ x : ℝ, |c * Torus.squash x| < 3 * c := fun x => by
    rw [abs_mul, abs_of_pos hc, mul_comm 3 c]
    exact mul_lt_mul_of_pos_left (Torus.squash_abs_lt x) hc
  have hrest : ∀ q, W₄.space q ∉ TotalSpace.proj '' K₁ := fun q hq => by
    refine hrQ (a := planeProj (coordMap D q)) ?_ ?_
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(hsq _).trans_le hcr, (hsq _).trans_le hcr⟩
    · refine ⟨_, hQ.subset hq, ?_⟩
      exact (W₃.proj_space _ : _)
  have hmono : StrictMono Torus.squash := strictMono_of_deriv_pos Torus.deriv_squash_pos
  have hone : ∀ x : ℝ, 1 ≤ |Torus.squash x| ↔ 1 ≤ |x| := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hx
      rw [Torus.squash_eq_self (le_of_lt (not_le.1 hx))] at h
      exact hx h
    · rcases le_abs.1 h with h | h
      · exact le_abs.2 (.inl ((Torus.squash_eq_self (x := 1) (by simp)).ge.trans
          (hmono.monotone h)))
      · have := (hmono.monotone (show x ≤ -1 by linarith)).trans_eq
          (Torus.squash_eq_self (x := -1) (by simp))
        exact le_abs.2 (.inr (by linarith))
  have harms : ∀ q, W₄.space q ∈ TotalSpace.proj ''
      localPiece (I := J) W₃.space (T ∩ outsideColumn c) ↔
      q ∈ T ∧ q ∉ modelBox := fun q => by
    have hDT : coordMap D q ∈ T ↔ q ∈ T := by
      rw [show coordMap D q = !₂[c * Torus.squash (q 0), c * Torus.squash (q 1), q 2] from
        PiLp.ext fun i => by fin_cases i <;> rfl]
      exact hT (fun x => c * Torus.squash x)
        ((mul_right_injective₀ hc.ne').comp Torus.squash_injective)
        (by simp [Torus.squash_eq_self]) q
    constructor
    · rintro ⟨_, ⟨u, ⟨⟨huT, huo⟩, -⟩, rfl⟩, hu⟩
      obtain rfl : u = coordMap D q := W₃.isPositiveEmbedding.1.injective hu
      refine ⟨hDT.1 huT, fun hb => ?_⟩
      simp only [outsideColumn, mem_ofPred_eq, coordMap_apply, D, Matrix.cons_val_zero,
        Matrix.cons_val_one, abs_mul, abs_of_pos hc, le_mul_iff_one_le_right hc, hone] at huo
      exact huo.elim (not_le.2 (hb 0)) (not_le.2 (hb 1))
    · rintro ⟨hqT, hqb⟩
      have hq2 := hS₀.arms_flat q hqT
      refine ⟨_, ⟨coordMap D q, ⟨⟨hDT.2 hqT, ?_⟩, fun i => ?_⟩, rfl⟩, rfl⟩
      · simp only [outsideColumn, mem_ofPred_eq, coordMap_apply, D, Matrix.cons_val_zero,
          Matrix.cons_val_one, abs_mul, abs_of_pos hc, le_mul_iff_one_le_right hc, hone]
        by_contra hh
        rw [not_or, not_le, not_le] at hh
        exact hqb fun i => by fin_cases i; exacts [hh.1, hh.2, by simp [hq2]]
      · fin_cases i
        · exact (hsq _).trans_le (by linarith)
        · exact (hsq _).trans_le (by linarith)
        · simp [D, hq2]
  have hW₂U : range W₂.space ⊆ p ⁻¹' U := by
    rintro _ ⟨q, rfl⟩
    exact hW₀U ⟨_, (W₂.proj_space q).symm⟩
  have hW₃U' : range W₃.space ⊆ p ⁻¹' U := hW₃.trans hW₂U
  have hW₃U : range W₃.base ⊆ U := range_subset_iff.2 fun z => by
    have hz := hW₃U' (mem_range_self !₂[z.1, z.2, 0])
    rw [mem_preimage, W₃.proj_space] at hz
    simpa [planeProj] using hz
  refine ⟨W₄, K₁ ∪ localPiece W₃.space (T ∩ outsideColumn c), ?_, fun q => ?_, ?_,
    fun S hS L hL => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hW₃U ⟨_, rfl⟩
  · rw [image_union, mem_union, or_iff_right (hrest q)]
    exact harms q
  · rintro y hy
    rw [image_union] at hy
    rcases hy with hy | ⟨_, ⟨q, -, rfl⟩, rfl⟩
    · rcases hK₁sub hy with ⟨_, ⟨a, ha, rfl⟩, rfl⟩ | h
      · rcases hfproj a with h | h
        · exact .inl (h ▸ ⟨a, ha, rfl⟩)
        · exact .inr (hφ.range_subset_interior h)
      · exact .inr (W₂.isPositiveEmbedding.range_subset_interior h)
    · exact .inr (W₃.isPositiveEmbedding.range_subset_interior (mem_range_self q))
  · obtain ⟨L', hiso', hL'⟩ := hf K S L hL
    rw [← hW₂] at hL'
    obtain ⟨L'', hiso'', hL''⟩ := hK₁ S hS L' hL'
    obtain ⟨L''', hiso''', hL'''⟩ := exists_isPinnedStep_hscale W₃.isPositiveEmbedding.2.1
      W₃.isPositiveEmbedding.1 W₃.isPositiveEmbedding.bijective_mfderiv hc (by linarith) hS
      hK₁half hL''
    refine ⟨L''', ((hiso'.mono hφU).trans (hiso''.mono hW₂U)).trans
      (hiso'''.mono hW₃U'), ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ hy ⟨q, hq, rfl⟩
      rw [image_union] at hy
      rcases hy with hy | hy
      · exact hrest q hy
      · exact ((harms q).1 hy).2 hq
    · rw [hL''']
      refine congrArg _ (image_congr fun q hq => ?_)
      rw [W₃.tangentMap_reparam (isCoordChange_squash hc) rfl q]
      refine congrArg (fun u => tangentMap (𝓡 3) J W₃.space ⟨u, vertical⟩) ?_
      ext i
      fin_cases i <;>
        simp [Torus.squash_eq_self (hq.2 0).le, Torus.squash_eq_self (hq.2 1).le]

/-- Injective maps fixing zero, used in both horizontal coordinates, keep the axes. -/
lemma mem_axesModel_congr (f : ℝ → ℝ) (hf : Injective f) (h0 : f 0 = 0)
    (q : EuclideanSpace ℝ (Fin 3)) :
    !₂[f (q 0), f (q 1), q 2] ∈ axesModel ↔ q ∈ axesModel := by
  have hz : ∀ x, f x = 0 ↔ x = 0 := fun x => ⟨fun h => hf (h.trans h0.symm), fun h => h ▸ h0⟩
  simp [axesModel, hz]

end Canon.FibreWindow
