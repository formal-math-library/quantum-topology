import Canon.Other.Proofs.Lemmas.Skein.Bigon.EdgeMoves

/-!
# A turnback that is far near the edge and linear at the right

The turnback whose part near the edge is the model turnback is traced so that near its ends it has
the parameter of the turnback of a smoothing. It has the same points, and a linear family joins
it to that turnback with both ends fixed.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace Canon.Skein.Bigon

open Real (smoothTransition)

variable {bl bt : ℝ}

/-- Zero up to `|s| = 1/4` and one from `|s| = 3/4` on. -/
def sideBlend (s : ℝ) : ℝ := smoothTransition (2 * s ^ 2 - 1 / 8)

/-- Across the strip in the retraced turnback. -/
def blendX (s : ℝ) : ℝ := farX s + sideBlend s * (turnedX s - farX s)

/-- The retraced turnback. -/
def blendArc (bl bt : ℝ) : Fin 1 → StripCurve :=
  fun _ => uCurve blendX farY fun s => slantHeight bl bt (blendX s) (farY s)

lemma farX_le_turnedX {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : farX s ≤ turnedX s := by
  have h1 : 192 * |s| ≤ smoothingWidth (192 * s) := by
    rw [smoothingWidth]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_abs s, bend_nonneg ((192 * s) ^ 2)]
  have h2 := turnX_le (farScale * s)
  have hk : farScale ^ 2 = 255 := Real.sq_sqrt (by norm_num)
  have h3 : |s| ≤ 1 := abs_le.2 hs
  rw [mul_pow, hk, ← sq_abs s] at h2
  rw [farX, turnedX]
  nlinarith [abs_nonneg s]

lemma sideBlend_of_le {s : ℝ} (h : |s| ≤ 1 / 4) : sideBlend s = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs s, abs_nonneg s])

lemma sideBlend_of_ge {s : ℝ} (h : 3 / 4 ≤ |s|) : sideBlend s = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs s])

lemma blendX_of_ge {s : ℝ} (h : 3 / 4 ≤ |s|) : blendX s = turnedX s := by
  rw [blendX, sideBlend_of_ge h]
  ring

lemma contDiff_blendX : ContDiff ℝ ∞ blendX := by
  have hf : ContDiff ℝ ∞ farX :=
    (contDiff_turnX.comp (contDiff_const.mul contDiff_id)).div_const 256
  have hg : ContDiff ℝ ∞ turnedX :=
    contDiff_const.add
      ((contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)).div_const 256)
  exact hf.add ((smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)).mul (hg.sub hf))

lemma blendX_mem_segment (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    farX s ≤ blendX s ∧ blendX s ≤ turnedX s := by
  have h0 : 0 ≤ sideBlend s := smoothTransition.nonneg _
  have h1 : sideBlend s ≤ 1 := smoothTransition.le_one _
  have := farX_le_turnedX hs
  simp only [blendX]
  constructor <;> nlinarith

lemma isTurn_blend (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) :
    IsTurn bl bt blendX farY fun s => slantHeight bl bt (blendX s) (farY s) := by
  have hf := isTurn_far (bl := bl) (bt := bt) hl ht
  have hg := isTurn_smoothing (bl := bl) (bt := bt) hl ht
  obtain ⟨hfs, hY, -⟩ := hf.shape.smooth
  have hgs := hg.shape.smooth.1
  have hs3 : ∀ {s : ℝ}, 3 / 4 ≤ |s| → blendX s = turnedX s := blendX_of_ge
  refine ⟨⟨⟨contDiff_blendX, hY, contDiff_slantHeight contDiff_blendX hY⟩,
    ⟨(hs3 (by norm_num)).trans hg.shape.ends.1, (hs3 (by norm_num)).trans hg.shape.ends.2⟩,
    fun s hs => ?_, fun s _ => slantHeight_mem hl ht (abs_turnWidth_le _), hf.shape.deriv_nonneg,
    hf.shape.deriv_pos, fun s hs hs' => ?_⟩, fun s hs => ?_, hf.position, ?_⟩
  · obtain ⟨a, b⟩ := blendX_mem_segment s (Ioo_subset_Icc_self hs)
    exact ⟨(hf.shape.interior s hs).1.trans_le a, b.trans_lt (hg.shape.interior s hs).2⟩
  · have db : HasDerivAt sideBlend
        (deriv smoothTransition (2 * s ^ 2 - 1 / 8) * (4 * s)) s :=
      (hasDerivAt_smoothTransition _).comp s
        ((((hasDerivAt_pow 2 s).const_mul 2).sub_const (1 / 8)).congr_deriv (by simp; ring))
    have df := (hfs.differentiable (by simp) s).hasDerivAt
    have dg := (hgs.differentiable (by simp) s).hasDerivAt
    have d : HasDerivAt blendX _ s := df.add (db.mul (dg.sub df))
    have a := hf.shape.deriv_side s hs hs'
    have b := hg.shape.deriv_side s hs hs'
    have h0 : 0 ≤ sideBlend s := smoothTransition.nonneg _
    have h1 : sideBlend s ≤ 1 := smoothTransition.le_one _
    have hD := deriv_smoothTransition_nonneg (2 * s ^ 2 - 1 / 8)
    rw [one_mul] at a b
    rw [d.deriv, one_mul,
      show s * (deriv farX s + (deriv smoothTransition (2 * s ^ 2 - 1 / 8) * (4 * s) *
          (turnedX s - farX s) + sideBlend s * (deriv turnedX s - deriv farX s))) =
        (1 - sideBlend s) * (s * deriv farX s) + sideBlend s * (s * deriv turnedX s) +
          4 * s ^ 2 * deriv smoothTransition (2 * s ^ 2 - 1 / 8) * (turnedX s - farX s) by
        ring]
    have h3 : 0 ≤ 4 * s ^ 2 * deriv smoothTransition (2 * s ^ 2 - 1 / 8) *
        (turnedX s - farX s) :=
      mul_nonneg (mul_nonneg (by positivity) hD) (sub_nonneg.2 (farX_le_turnedX hs))
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e] at *; linarith
    · nlinarith [mul_pos e b, mul_nonneg (sub_nonneg.2 h1) a.le]
  · have hs' : s ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨a, b⟩ := abs_lt.1 hs
      constructor <;> linarith
    have h := (blendX_mem_segment s hs').2.trans (hg.window s hs).1
    exact ⟨h, Icc_subset_Ioo (by norm_num) (by norm_num)
      (slantHeight_window h (abs_turnWidth_le _))⟩
  · have e1 : blendX 1 = 1 := (hs3 (by norm_num)).trans hg.shape.ends.2
    have e2 : blendX (-1) = 1 := (hs3 (by norm_num)).trans hg.shape.ends.1
    have y := hf.position 1 (by norm_num)
    simp only [e1, e2, slantHeight_one, y.1, y.2, rightHeight_bot, rightHeight_top, and_self]

lemma farY_of_le {s : ℝ} (h : s ≤ -(1 / 4)) : farY s = -(1 / 4) := by
  have := farScale_bounds
  exact turnWidth_of_le (by nlinarith)

lemma farY_of_ge {s : ℝ} (h : 1 / 4 ≤ s) : farY s = 1 / 4 := by
  have := farScale_bounds
  exact turnWidth_of_ge (by nlinarith)

lemma blendX_neg (s : ℝ) : blendX (-s) = blendX s := by
  simp only [blendX, sideBlend, farX, turnedX, mul_neg, turnX_neg, neg_sq]
  simp only [smoothingWidth, neg_sq]

/-- The retraced turnback has the points of the far one. -/
lemma coordSet_blendArc (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) :
    coordSet (fun i : Fin 0 => i.elim0) (blendArc bl bt) =
      coordSet (fun i : Fin 0 => i.elim0) (farArc bl bt) := by
  have hf := isTurn_far (bl := bl) (bt := bt) hl ht
  have hb := isTurn_blend (bl := bl) (bt := bt) hl ht
  have hp := farScale_bounds.1
  have hmono : ∀ s ∈ Icc (1 / 4 : ℝ) 1, farX (1 / 4) ≤ farX s := fun s hs => by
    have := strictMonoOn_turnX.monotoneOn (show farScale * (1 / 4) ∈ Ici (0 : ℝ) by
      simp only [mem_Ici]; positivity) (show farScale * s ∈ Ici (0 : ℝ) by
      simp only [mem_Ici]; nlinarith [hs.1]) (by nlinarith [hs.1])
    simp only [farX]
    linarith
  have hb4 : blendX (1 / 4) = farX (1 / 4) := by
    rw [blendX, sideBlend_of_le (by norm_num)]; ring
  have hfneg : ∀ s, farX (-s) = farX s := fun s => by simp [farX, turnX_neg]
  have key : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∃ u ∈ Icc (-1 : ℝ) 1, farX u = blendX s ∧ farY u = farY s) ∧
        ∃ u ∈ Icc (-1 : ℝ) 1, blendX u = farX s ∧ farY u = farY s := by
    intro s hs
    rcases le_or_gt |s| (1 / 4) with h | h
    · have e : blendX s = farX s := by rw [blendX, sideBlend_of_le h]; ring
      exact ⟨⟨s, hs, e.symm, rfl⟩, ⟨s, hs, e, rfl⟩⟩
    have ha : |s| ∈ Icc (1 / 4 : ℝ) 1 := ⟨h.le, abs_le.2 hs⟩
    have hrange : ∀ {φ : ℝ → ℝ}, Continuous φ → φ (1 / 4) = farX (1 / 4) → φ 1 = 1 →
        ∀ v ∈ Icc (farX (1 / 4)) 1, ∃ u ∈ Icc (1 / 4 : ℝ) 1, φ u = v := fun hc h4 h1 v hv => by
      have hi := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 1 by norm_num) hc.continuousOn
      rw [h4, h1] at hi
      exact hi hv
    have le1 : ∀ {ξ η ζ : ℝ → ℝ}, IsTurn bl bt ξ η ζ → ∀ u ∈ Icc (-1 : ℝ) 1, ξ u ≤ 1 := by
      intro ξ η ζ hT u hu
      rcases eq_or_lt_of_le hu.1 with e | e
      · rw [← e, hT.shape.ends.1]
      rcases eq_or_lt_of_le hu.2 with e' | e'
      · rw [e', hT.shape.ends.2]
      · exact (hT.shape.interior u ⟨e, e'⟩).2.le
    have hI : |s| ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    obtain ⟨u, hu, eu⟩ := hrange hf.shape.smooth.1.continuous rfl hf.shape.ends.2 (blendX |s|)
      ⟨(hmono _ ha).trans (blendX_mem_segment _ hI).1, le1 hb _ hI⟩
    obtain ⟨w, hw, ew⟩ := hrange contDiff_blendX.continuous hb4 hb.shape.ends.2 (farX |s|)
      ⟨hmono _ ha, le1 hf _ hI⟩
    rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at eu ew h
    · exact ⟨⟨u, ⟨by linarith [hu.1], hu.2⟩, eu,
          (farY_of_ge hu.1).trans (farY_of_ge h.le).symm⟩,
        ⟨w, ⟨by linarith [hw.1], hw.2⟩, ew, (farY_of_ge hw.1).trans (farY_of_ge h.le).symm⟩⟩
    · rw [blendX_neg] at eu
      rw [hfneg] at ew
      exact ⟨⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, (hfneg u).trans eu,
          (farY_of_le (by linarith [hu.1])).trans (farY_of_le (by linarith)).symm⟩,
        ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, (blendX_neg w).trans ew,
          (farY_of_le (by linarith [hw.1])).trans (farY_of_le (by linarith)).symm⟩⟩
  ext q
  rw [mem_coordSet_arcs, mem_coordSet_arcs, Fin.exists_fin_one, Fin.exists_fin_one]
  constructor <;> rintro ⟨t, hτ, rfl⟩
  · obtain ⟨u, hu, ex, ey⟩ := (key _ (two_mul_sub_one_mem hτ)).1
    refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    have e : 2 * ((u + 1) / 2) - 1 = u := by ring
    simp [farArc, blendArc, StripCurve.coord, uCurve, e, ex, ey]
  · obtain ⟨u, hu, ex, ey⟩ := (key _ (two_mul_sub_one_mem hτ)).2
    refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    have e : 2 * ((u + 1) / 2) - 1 = u := by ring
    simp [farArc, blendArc, StripCurve.coord, uCurve, e, ex, ey]

/-- Near its ends the retraced turnback is the turnback of a smoothing. -/
lemma blendArc_coord_of_ge {t : ℝ} (h : 15 / 16 ≤ |2 * t - 1|) :
    (blendArc bl bt 0).coord t = (turnedArc bl bt 0).coord t := by
  set s := 2 * t - 1
  have hx : blendX s = turnedX s := blendX_of_ge (by linarith)
  have hy : farY s = turnedY s := by
    rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
    · rw [farY_of_ge (by linarith), turnedY, crossY_of_two_le (by linarith)]
    · rw [farY_of_le (by linarith), turnedY, crossY_of_le_neg_two (by linarith)]
  have h7 : 7 / 8 ≤ turnedX s := by
    have : 192 * |s| ≤ smoothingWidth (192 * s) := by
      rw [smoothingWidth]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_abs s, bend_nonneg ((192 * s) ^ 2)]
    rw [turnedX]; linarith
  have e : ∀ y, slantHeight bl bt (turnedX s) y = pairHeight bl bt (turnedX s) y := fun y => by
    have : lateRamp (turnedX s) = 1 := smoothTransition.one_of_one_le (by linarith)
    rw [slantHeight, pairHeight, this]; ring
  simp [blendArc, turnedArc, StripCurve.coord, uCurve, ← hy, e, hx, s]

end Canon.Skein.Bigon

end
