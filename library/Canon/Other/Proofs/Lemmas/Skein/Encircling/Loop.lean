import Canon.Other.Proofs.Lemmas.Skein.Encircling.Exchange
import Canon.Other.Proofs.Lemmas.Skein.Encircling.LoopSmoothing

/-!
# A loop round straight strands

A round loop that goes round straight strands in a box is resolved at a crossing with one of them,
lifted to it. Either smoothing is that strand winding once round the others with one full turn of
its framing, so up to links that meet some level in two points fewer the loop multiplies the class
by `-A ^ (2n + 2) - A ^ -(2n + 2)`, where `n` is the number of strands.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space axis)

lemma isPath_liftPath : IsPath liftPath where
  smooth := (contDiff_const.mul contDiff_liftBump).prodMk contDiff_const
  eq_zero y hy := by simp [liftPath, liftBump_eq_zero (by linarith : 1 / 4 ≤ |y|)]
  mem_box y := by
    obtain ⟨h0, h1⟩ := liftBump_mem y
    refine ⟨?_, by simp [liftPath]⟩
    show |11 / 16 * liftBump y| < 1
    rw [abs_of_nonneg (by positivity)]
    linarith

lemma isTurning_liftAngle : IsTurning liftAngle 0 where
  smooth := contDiff_const.mul contDiff_liftBump
  low y hy := by
    rw [liftAngle, liftBump_eq_zero (le_abs.2 (.inr (by linarith))), mul_zero]
  high y hy := by
    rw [liftAngle, liftBump_eq_zero (le_abs.2 (.inl (by linarith))), mul_zero]
    simp

lemma isClosed_image_fst_meridianSet (r : ℝ) : IsClosed (Prod.fst '' meridianSet r) := by
  rw [meridianSet, ← range_comp]
  refine (Periodic.compact_of_continuous (c := 2 * π) (fun t => ?_) two_pi_pos.ne' ?_).isClosed
  · simp [circlePt_eq, polarPt_add_two_pi]
  · show Continuous (circlePt r)
    refine continuous_iff_continuousAt.2 fun t => (LineKink.hasDerivAt_of_coords
      (γ := circlePt r) (d := !₂[-(r * sin t), 0, -(r * cos t)]) fun j => ?_).continuousAt
    fin_cases j
    · simpa [circlePt] using (hasDerivAt_cos t).const_mul r
    · simpa [circlePt] using hasDerivAt_const t (0 : ℝ)
    · simpa [circlePt] using ((hasDerivAt_sin t).const_mul r).fun_neg

/-- The linear homotopy to the lifted strand misses the loop and the straight strands left of
it. -/
lemma lift_blend_notMem {X : Finset ℝ} (hX : ∀ x ∈ X, x < 0) (s y : ℝ) :
    graphPt (blend s 0 (liftPath y)) y ∉ Prod.fst '' (lineSet X ∪ meridianSet (3 / 4)) := by
  have hx : (blend s 0 (liftPath y)).1 ∈ Icc (0 : ℝ) (11 / 16) := by
    obtain ⟨h0, h1⟩ := liftBump_mem y
    obtain ⟨t0, t1⟩ := LineKink.smoothTransition_mem s
    simp only [blend_apply_fst, liftPath, Prod.fst_zero, mul_zero, zero_add, mem_Icc]
    constructor
    · positivity
    · nlinarith
  rw [image_union]
  rintro (h | ⟨_, ⟨t, rfl⟩, e⟩)
  · obtain ⟨h0, -⟩ := mem_image_fst_lineSet.1 h
    exact absurd (hX _ h0) (not_lt.2 hx.1)
  · have e0 : 3 / 4 * cos t = (blend s 0 (liftPath y)).1 := congrArg (fun p : Space => p 0) e
    have e2 : -(3 / 4 * sin t) = (blend s 0 (liftPath y)).2 := congrArg (fun p : Space => p 2) e
    simp only [blend_apply_snd, liftPath, Prod.snd_zero, mul_zero, add_zero] at e2
    have hc : cos t = 1 ∨ cos t = -1 := sin_eq_zero_iff_cos_eq.1 (by linarith)
    rcases hc with hc | hc <;> rw [hc] at e0 <;> linarith [hx.1, hx.2]

variable {e : ℝ}

/-- The moving strand misses the straight strands. -/
lemma loopFamily_notMem {X : Finset ℝ} (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (he : e = 1 ∨ e = -1) (s σ : ℝ) :
    (loopFamily e (s, σ)).1 ∉ Prod.fst '' lineSet X := fun h => by
  obtain ⟨hx, hz⟩ := mem_image_fst_lineSet.1 h
  obtain ⟨hx1, hx2⟩ := hX _ hx
  simp only [loopFamily, graphPt_zero, graphPt_two, loopPos] at hx1 hx2 hz
  obtain ⟨r1, -⟩ := loopRadius_mem σ
  obtain ⟨b0, -⟩ := liftBump_mem (loopHeight σ)
  have he' : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hpos : 0 < loopRadius σ * liftBump (loopHeight σ) := by
    rcases (mul_nonneg (by linarith : 0 ≤ loopRadius σ) b0).eq_or_lt with h0 | h0
    · simp [← h0] at hx2
    · exact h0
  have hs : sin (runAngle σ) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 hz)).resolve_left he')).resolve_left hpos.ne'
  rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc
  · rw [hc] at hx2; linarith
  rw [hc] at hx1
  by_cases hb : -(1 / 2) ≤ startPos σ ∧ finishPos σ ≤ 1 / 2
  · rw [(abs_loopHeight_lt_eighth hb.1 hb.2).2] at hx1
    linarith
  · rw [not_and_or, not_le, not_le] at hb
    rcases hb with hb | hb
    · rw [(running_of_le hb.le).1, cos_zero] at hc; norm_num at hc
    · rw [(running_of_ge hb.le).1, cos_two_pi] at hc; norm_num at hc

lemma runAngle_of_abs_le {σ : ℝ} (h : |σ| ≤ 1 / 8) :
    runAngle σ = 4 * π * (σ + 1 / 4) ∧ loopHeight σ = 0 ∧ loopRadius σ = 3 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨hT, hy, hr⟩ := running_of_mid (σ := σ)
    (by rw [startPos, le_div_iff₀ loopWidth_pos, loopWidth]; linarith)
    (by rw [finishPos, div_le_iff₀ loopWidth_pos, loopWidth]; linarith)
  exact ⟨hT, by rw [loopHeight, hy, spreadHeight_of_abs_le (by norm_num)], hr⟩

/-- The strand along the loop winds once round the positions in `(-1/2, 0)`. -/
lemma isWinding_loopPos {X : Finset ℝ} (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (he : e = 1 ∨ e = -1) : IsWinding e X ∅ (loopPos e) where
  isPath := isPath_loopPos he
  gt_out _ _ hx := absurd hx (Finset.notMem_empty _)
  outer σ hσ x hx := by
    refine (hX x hx).2.trans_le ?_
    refine mul_nonneg (mul_nonneg (by linarith [(loopRadius_mem σ).1]) (liftBump_mem _).1) ?_
    obtain ⟨T0, T2⟩ := runAngle_mem σ
    have h8 := fun {a : ℝ} (ha : |a| ≤ 1 / 8) => (runAngle_of_abs_le ha).1
    rcases le_abs.1 hσ with h | h
    · have := monotone_runAngle h
      rw [h8 (a := 1 / 8) (by norm_num)] at this
      rw [← cos_sub_two_pi]
      exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [pi_pos]⟩
    · have := monotone_runAngle (show σ ≤ -(1 / 8) by linarith)
      rw [h8 (a := -(1 / 8)) (by norm_num)] at this
      exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  inner σ hσ x hx := by
    obtain ⟨hT, hy, hr⟩ := runAngle_of_abs_le (σ := σ) (hσ.trans (by norm_num))
    show loopRadius σ * liftBump (loopHeight σ) * cos (runAngle σ) < x
    rw [hT, hy, hr, liftBump_eq_one (by norm_num), mul_one,
      show 4 * π * (σ + 1 / 4) = 4 * π * σ + π by ring, cos_add_pi]
    obtain ⟨h1, h2⟩ := abs_le.1 hσ
    have hc : cos (π / 6) ≤ cos (4 * π * σ) := by
      rw [← cos_abs (4 * π * σ)]
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
      nlinarith [pi_pos]
    rw [cos_pi_div_six] at hc
    have h3 : (4 / 3 : ℝ) ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith [(hX x hx).1]
  going σ hσ _ := by
    obtain ⟨h1, h2⟩ := hσ
    obtain ⟨hT, hy, hr⟩ := runAngle_of_abs_le (σ := σ) (abs_le.2 ⟨h1, by linarith⟩)
    have hs : 0 < sin (runAngle σ) := by
      rw [hT]; exact sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    show e * -(e * _) < 0
    rw [hy, hr, liftBump_eq_one (by norm_num)]
    rcases he with rfl | rfl <;> linarith
  returning σ hσ _ := by
    obtain ⟨h1, h2⟩ := hσ
    obtain ⟨hT, hy, hr⟩ := runAngle_of_abs_le (σ := σ) (abs_le.2 ⟨by linarith, h2⟩)
    have hs : sin (runAngle σ) < 0 := by
      rw [hT, show 4 * π * (σ + 1 / 4) = 4 * π * σ + π by ring, sin_add_pi, neg_lt_zero]
      exact sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    show 0 < e * -(e * _)
    rw [hy, hr, liftBump_eq_one (by norm_num)]
    rcases he with rfl | rfl <;> linarith

/-- A standard path that winds once round all positions in `(-1/2, 0)`. -/
lemma isWinding_excursion_all {X : Finset ℝ} (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (he : e = 1 ∨ e = -1) : IsWinding e X ∅ (excursion e (-(1 / 2)) 0) where
  isPath := by
    refine ⟨contDiff_excursion, fun y hy => ?_, fun y => ⟨?_, ?_⟩⟩
    · obtain ⟨h1, h2, -⟩ := eq_zero_of_half_le hy
      simp [excursion, h1, h2]
    · refine abs_cut_mul_lt (outCut_mem y) fun _ => ?_
      norm_num [abs_div]
    · exact (abs_excursion_snd_le _ _ _ y).trans_lt (by norm_num)
  gt_out _ _ hx := absurd hx (Finset.notMem_empty _)
  outer y hy x hx := by
    simpa [excursion, outCut_eq_one hy] using (hX x hx).2
  inner y hy x hx := by
    have hcut : outCut y = 0 := outCut_eq_zero (by linarith [bendRadius_le y])
    simpa [excursion, hcut] using (hX x hx).1
  going y hy _ := (IsSplit.going_returning he y).1 hy
  returning y hy _ := (IsSplit.going_returning he y).2 hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {φ : Space → M} {C : Set (TangentBundle I M)}
  {L L₀ : FramedLink I M} {X : Finset ℝ}

lemma lineSet_insert_zero (X : Finset ℝ) : lineSet (insert 0 X) = axisSet ∪ lineSet X := by
  rw [lineSet_insert, ← graphSet_zero]; rfl

omit [T2Space M] in
/-- The strand through the origin among straight strands left of it. -/
lemma isStrand_of_holds (hφ : IsPositiveEmbedding o φ) (hX : ∀ x ∈ X, x < 0)
    (h : HoldsInBox φ C (lineSet (insert 0 X)) L) : IsStrand φ C (lineSet X) L :=
  ⟨hφ.1, hφ.2.1, fun p => hφ.bijective_mfderiv p, lineSet_insert_zero X ▸ h,
    isClosed_image_fst_lineSet X, fun σ hσ => by
      simpa [axis] using hX _ (mem_image_fst_lineSet.1 hσ).1⟩

/-- The strand may be lifted towards the loop. -/
lemma exists_lifted (hφ : IsPositiveEmbedding o φ) (hX : ∀ x ∈ X, x < 0)
    (h : HoldsInBox φ C (lineSet (insert 0 X) ∪ meridianSet (3 / 4)) L) :
    ∃ L', HoldsInBox φ C (liftedSet X) L' ∧ L.IsIsotopic L' := by
  have hS : IsStrand φ C (lineSet X ∪ meridianSet (3 / 4)) L := by
    refine ⟨hφ.1, hφ.2.1, fun p => hφ.bijective_mfderiv p, ?_, ?_, fun σ hσ => ?_⟩
    · rwa [← union_assoc, ← lineSet_insert_zero]
    · rw [image_union]
      exact (isClosed_image_fst_lineSet X).union (isClosed_image_fst_meridianSet _)
    · exact lift_blend_notMem hX 0 σ
        (by simpa [blend_eq_zero_left le_rfl, graphPt_zero_eq_axis] using hσ)
  have hav := lift_blend_notMem hX
  have hne := angleFrame_ne_zero liftAngle
  obtain ⟨L', hL'⟩ := hS.exists_holds_path isPath_liftPath isTurning_liftAngle.isFrame hne
    (fun y => by simpa [blend_eq_one_right le_rfl] using hav 1 y)
  refine ⟨L', hL', hS.isIsotopic_paths isPath_zero isPath_liftPath isFrame_vertical
    isTurning_liftAngle.isFrame (fun s y => ?_) (fun s y _ => hav s y) ?_ hL'⟩
  · intro hz
    obtain ⟨b0, b1⟩ := liftBump_mem y
    have hc : 0 ≤ cos (liftAngle y) :=
      cos_nonneg_of_mem_Icc ⟨by rw [liftAngle]; nlinarith [pi_pos],
        by rw [liftAngle]; nlinarith [pi_pos]⟩
    obtain ⟨t0, t1⟩ := LineKink.smoothTransition_mem s
    have h1 : (1 - smoothTransition s) * 0 + smoothTransition s * sin (liftAngle y) = 0 :=
      congrArg Prod.fst hz
    have h2 : (1 - smoothTransition s) * 1 + smoothTransition s * cos (liftAngle y) = 0 :=
      congrArg Prod.snd hz
    have ht : smoothTransition s = 1 := by nlinarith [mul_nonneg t0 hc]
    rw [ht] at h1 h2
    exact hne y (Prod.ext (by simpa [angleFrame] using h1) (by simpa [angleFrame] using h2))
  · rw [framedGraph_vertical, graphSet_zero]
    exact hS.holds

/-- A link with the strand that runs along the loop is the twisted winding link. -/
lemma exists_turning (hφ : IsPositiveEmbedding o φ) (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (hS : IsStrand φ C (lineSet X) L₀) {k : ℤ} (hk : k = 1 ∨ k = -1) {LS W : FramedLink I M}
    (hLS : HoldsInBox φ C (memberSet (loopFamily (k : ℝ)) 0 ∪ lineSet X) LS)
    {P : ℝ → ℝ × ℝ} (hP : IsWinding (k : ℝ) X ∅ P)
    (hW : HoldsInBox φ C (graphSet P ∪ lineSet X) W) (A : Rˣ) :
    SkeinModule.mk o R A LS = (-((A ^ k : Rˣ) : R) ^ 3) • SkeinModule.mk o R A W := by
  have he : (k : ℝ) = 1 ∨ (k : ℝ) = -1 := by rcases hk with rfl | rfl <;> simp
  have hav : ∀ s σ, |σ| < 1 → (loopFamily (k : ℝ) (s, σ)).1 ∉ Prod.fst '' lineSet X :=
    fun s σ _ => loopFamily_notMem hX he s σ
  have hfam := isLocalFamily_loopFamily hk
  obtain ⟨L₁, hL₁⟩ := hS.exists_holds_member hfam hav 1
  have hiso₁ := hS.isIsotopic hfam hav hLS hL₁
  rw [memberSet_loopFamily_one] at hL₁
  have hloop := isWinding_loopPos hX he
  have hexc := isWinding_excursion_all hX he
  set θ := loopAngle (k : ℝ)
  have hθ : IsTurning θ k := isTurning_loopAngle
  have hnot : ∀ y, graphPt (excursion (k : ℝ) (-(1 / 2)) 0 y) y ∉ Prod.fst '' lineSet X :=
    fun y => by simpa using hexc.notMem y
  obtain ⟨L₂, hL₂⟩ := hS.exists_holds_path hexc.isPath hθ.isFrame (angleFrame_ne_zero θ) hnot
  have hiso₂ := hS.isIsotopic_paths hloop.isPath hexc.isPath hθ.isFrame hθ.isFrame
    (fun s y => by rw [blend_self]; exact angleFrame_ne_zero θ y)
    (fun s y _ => by simpa using hloop.blend_notMem hexc s y) hL₁ hL₂
  obtain ⟨L₃, hL₃⟩ := hS.exists_holds_path hexc.isPath isFrame_vertical (fun _ => by simp) hnot
  have hS' : IsStrand φ C (lineSet (X ∪ ∅)) L₀ := by rwa [Finset.union_empty]
  have hiso₃ : W.IsIsotopic L₃ := hS'.isIsotopic_winding hP hexc
    (by rwa [Finset.union_empty]) (by rw [Finset.union_empty, ← framedGraph_vertical]; exact hL₃)
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso₁, SkeinModule.mk_eq_mk_of_isIsotopic hiso₂,
    SkeinModule.mk_eq_mk_of_isIsotopic hiso₃]
  rw [← angleFrame_zero] at hL₃
  have hstraight : ∀ y : ℝ, 5 / 16 ≤ y → excursion (k : ℝ) (-(1 / 2)) 0 y = 0 := fun y hy => by
    have hy' : 5 / 16 ≤ |y| := hy.trans (le_abs_self y)
    simp [excursion, outCut_eq_one (by linarith : 1 / 8 ≤ |y|),
      liftCut_eq_one (by linarith : 3 / 16 ≤ |y|)]
  rcases hk with rfl | rfl
  · rw [zpow_one]
    exact mk_one_more_turn hφ A (fun x hx => (hX x hx).2) hS hexc.isPath hstraight hnot
      isTurning_zero (by simpa using hθ) hL₃ hL₂
  · have h := mk_one_more_turn (R := R) hφ A (fun x hx => (hX x hx).2) hS hexc.isPath hstraight
      hnot hθ (by simpa using isTurning_zero) hL₂ hL₃
    rw [h, smul_smul, zpow_neg_one, show (-((A⁻¹ : Rˣ) : R) ^ 3) * (-(A : R) ^ 3) = 1 by
      rw [neg_mul_neg, ← mul_pow, Units.inv_mul, one_pow], one_smul]

/-- **The loop, resolved at one strand.** A loop round straight strands is a combination of the
last strand winding in the two senses round the others. -/
theorem mk_encircled_eq (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (h : HoldsInBox φ C (lineSet (insert 0 X) ∪ meridianSet (3 / 4)) L)
    (h₀ : HoldsInBox φ C (lineSet (insert 0 X)) L₀) {P Q : ℝ → ℝ × ℝ}
    (hP : IsWinding 1 X ∅ P) (hQ : IsWinding (-1) X ∅ Q) {W W' : FramedLink I M}
    (hW : HoldsInBox φ C (graphSet P ∪ lineSet X) W)
    (hW' : HoldsInBox φ C (graphSet Q ∪ lineSet X) W') :
    SkeinModule.mk o R A L = ((A : R) * -(A : R) ^ 3) • SkeinModule.mk o R A W +
      (((A⁻¹ : Rˣ) : R) * -((A⁻¹ : Rˣ) : R) ^ 3) • SkeinModule.mk o R A W' := by
  have hneg : ∀ x ∈ X, x < 0 := fun x hx => (hX x hx).2
  have hS := isStrand_of_holds hφ hneg h₀
  obtain ⟨L₁, hL₁, hiso⟩ := exists_lifted hφ hneg h
  have hψ : IsPositiveEmbedding o (φ ∘ loopChart) :=
    isPositiveEmbedding_loopChart.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
  have hcross := hL₁.agreesWith_chart hφ.2.1 hφ.1.injective contDiff_loopChart
    image_loopChart_subset (chartImage_crossingModel hneg)
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hψ hcross
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso,
    SkeinModule.mk_kauffmanTriple (R := R) (A := A) ⟨_, _, hψ, hcross, hA, hB⟩]
  have hmodelA : smoothingModelA = graphModel ((1 : ℤ) : ℝ) := by
    ext p; rw [mem_smoothingModelA_iff]; simp [graphModel]
  have hmodelB : smoothingModelB = graphModel ((-1 : ℤ) : ℝ) := by
    ext p; rw [mem_smoothingModelB_iff]; simp [graphModel, sub_eq_add_neg]
  rw [hmodelA] at hA
  rw [hmodelB] at hB
  have hA' := holdsInBox_of_agreesWith_chart h.1 hφ.2.1 contDiff_loopChart image_loopChart_subset hA
  have hB' := holdsInBox_of_agreesWith_chart h.1 hφ.2.1 contDiff_loopChart image_loopChart_subset hB
  rw [smoothed_eq (by simp) hneg] at hA' hB'
  rw [exists_turning hφ hX hS (k := 1) (.inl rfl) hA' (by simpa using hP) hW A,
    exists_turning hφ hX hS (k := -1) (.inr rfl) hB' (by simpa using hQ) hW' A,
    smul_smul, smul_smul, zpow_one, zpow_neg_one]

/-- **Encircling.** A loop round `n` straight strands in a box is, up to links that meet some
level in two points fewer, `-A ^ (2n + 2) - A ^ -(2n + 2)` times the strands. -/
theorem mk_encircled_sub_smul_mem (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (h : HoldsInBox φ C (lineSet (insert 0 X) ∪ meridianSet (3 / 4)) L)
    (h₀ : HoldsInBox φ C (lineSet (insert 0 X)) L₀) {n : ℕ} (hn : n = X.card + 1) :
    SkeinModule.mk o R A L -
      (-(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)) • SkeinModule.mk o R A L₀ ∈
        fewerSpan o R A φ C n := by
  have hneg : ∀ x ∈ X, x < 0 := fun x hx => (hX x hx).2
  have hS := isStrand_of_holds hφ hneg h₀
  have hS' : IsStrand φ C (lineSet (X ∪ ∅)) L₀ := by rwa [Finset.union_empty]
  have key : ∀ {k : ℤ}, k = 1 ∨ k = -1 → ∃ W, HoldsInBox φ C
      (graphSet (excursion (k : ℝ) (-(1 / 2)) 0) ∪ lineSet X) W ∧
      SkeinModule.mk o R A W - ((A ^ (2 * k * X.card) : Rˣ) : R) • SkeinModule.mk o R A L₀ ∈
        fewerSpan o R A φ C n := fun {k} hk => by
    have hexc := isWinding_excursion_all hX (e := (k : ℝ)) (by rcases hk with rfl | rfl <;> simp)
    obtain ⟨W, hW⟩ := hS'.exists_holds_path hexc.isPath isFrame_vertical (fun _ => by simp)
      hexc.notMem
    rw [framedGraph_vertical] at hW
    refine ⟨W, by rwa [Finset.union_empty] at hW, ?_⟩
    exact mk_winding_sub_smul_mem hφ A hk (by simpa using hX) (by simp) (by simp [hn]) hS' hexc hW
  obtain ⟨W, hW, hWm⟩ := key (k := 1) (.inl rfl)
  obtain ⟨W', hW', hWm'⟩ := key (k := -1) (.inr rfl)
  rw [mk_encircled_eq hφ A hX h h₀
    (by simpa using isWinding_excursion_all hX (e := ((1 : ℤ) : ℝ)) (by simp))
    (by simpa using isWinding_excursion_all hX (e := ((-1 : ℤ) : ℝ)) (by simp))
    (by simpa using hW) (by simpa using hW')]
  have := Submodule.add_mem _ (Submodule.smul_mem _ ((A : R) * -(A : R) ^ 3) hWm)
    (Submodule.smul_mem _ (((A⁻¹ : Rˣ) : R) * -((A⁻¹ : Rˣ) : R) ^ 3) hWm')
  have e1 : ((A ^ (2 * (1 : ℤ) * X.card) : Rˣ) : R) = (A : R) ^ (2 * X.card) := by
    rw [mul_one, ← Nat.cast_ofNat, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have e2 : ((A ^ (2 * (-1 : ℤ) * X.card) : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ (2 * X.card) := by
    rw [mul_neg_one, neg_mul, zpow_neg, ← inv_zpow, ← Nat.cast_ofNat, ← Nat.cast_mul,
      zpow_natCast, Units.val_pow_eq_pow_val]
  rw [e1, e2] at this
  convert this using 1
  simp only [hn, smul_sub, sub_smul, smul_smul]
  rw [sub_add_sub_comm, ← add_smul, ← sub_smul]
  congr 2
  ring

end Canon.Skein.Encircling
