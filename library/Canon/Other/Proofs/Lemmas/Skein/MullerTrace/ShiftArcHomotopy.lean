import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftTangle

/-!
# Homotopies of slid arcs

A slid arc is joined to the arc in the boxes, by segments in their coordinates. So an arc from a
marked point back to it which contracts to that point slides to an arc which is homotopic, with its
ends fixed and off the marked points, to the segment of the boundary between its ends.

## Main declarations

* `Canon.MarkedSurface.ShiftBoxes.exists_homotopy_slideCurve`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S) (D : CurveDiagram S) {i : Fin D.numCurves}

/-- In a box the segment from a point of a slid arc to the point of the arc stays in the box. -/
lemma segment_slideCurve_mem (hi : D.isArc i = true) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {q : S.marked} (hq : D.curve i t ∈ (B.box q).nbhd) :
    B.slideCurve D i t ∈ (B.box q).nbhd ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • (B.box q).coord (B.slideCurve D i t) + u • (B.box q).coord (D.curve i t) ∈
        (B.box q).coord '' (B.box q).nbhd := by
  set K := B.box q
  have hconv : ∀ {v w : EuclideanSpace ℝ (Fin 2)}, 0 ≤ v 0 → 0 ≤ w 0 → (∀ k, |v k| ≤ 2) →
      (∀ k, |w k| ≤ 2) → ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • v + u • w ∈ K.coord '' K.nbhd := by
    intro v w hv hw hv2 hw2 u hu
    refine K.mem_image _ ?_ fun k => abs_le.2 ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hv) (mul_nonneg hu.1 hw)
    · obtain ⟨a, b⟩ := abs_le.1 (hv2 k)
      obtain ⟨a', b'⟩ := abs_le.1 (hw2 k)
      constructor <;> nlinarith [hu.1, hu.2]
  rcases mem_innerDomain_or_eq_endParam (show t ∈ paramDomain (D.isArc i) by rw [hi]; exact ht) with
    hin | ⟨-, b, rfl⟩
  · rw [B.slideCurve_inner D hin]
    have hb := notMem_boundary_inner D hin
    obtain ⟨hs, hc⟩ := B.slide_mem hq hb
    refine ⟨hs, fun u hu => ?_⟩
    rw [hc]
    by_cases h : ∀ k, |K.coord (D.curve i t) k| < 2
    · exact hconv ((K.coord_nonneg _ hs).trans_eq (congrArg (fun v => v.ofLp 0) hc))
        (K.coord_nonneg _ hq) (fun k => (shiftPlane_mem_square (B.coord_pos hq hb) h k).le)
        (fun k => (h k).le) u hu
    · push Not at h
      rw [shiftPlane_eq_self h, ← add_smul, sub_add_cancel, one_smul]
      exact mem_image_of_mem _ hq
  · have hm := D.isTransverse.end_mem_marked hi b
    obtain rfl : (⟨_, hm⟩ : S.marked) = q := Subtype.ext (B.eq_of_mem q _ hm hq)
    rw [B.slideCurve_end D hi b]
    obtain ⟨hn, hc⟩ := B.edgePlace_mem ⟨_, hm⟩ (endVelocity S (D.curve i) b)
    refine ⟨hn, fun u hu => ?_⟩
    rw [hc, show K.coord (D.curve i (endParam b)) = 0 from K.coord_self]
    refine hconv (by simp) (by simp) (fun k => ?_) (fun k => by simp) u hu
    obtain ⟨h1, h2⟩ := shiftAngle_mem (differential (𝓡∂ 2) (𝓡 2) K.coord (D.curve i (endParam b))
      (endVelocity S (D.curve i) b) 1 / differential (𝓡∂ 2) (𝓡 2) K.coord
        (D.curve i (endParam b)) (endVelocity S (D.curve i) b) 0)
    fin_cases k
    · simp
    · simp only [K] at h1 h2
      simpa [abs_of_pos h1] using h2.le.trans (show (1 : ℝ) / 5 ≤ 2 by norm_num)

open Classical in
/-- The segments in the boxes from a slid arc to the arc. -/
def unslideSegment (i : Fin D.numCurves) (q : ℝ × ℝ) : S.carrier :=
  if h : ∃ p, D.curve i q.2 ∈ (B.box p).nbhd then
    (B.box h.choose).point ((1 - q.1) • (B.box h.choose).coord (B.slideCurve D i q.2) +
      q.1 • (B.box h.choose).coord (D.curve i q.2))
  else D.curve i q.2

lemma unslideSegment_eq {q : ℝ × ℝ} {p : S.marked} (hp : D.curve i q.2 ∈ (B.box p).nbhd) :
    B.unslideSegment D i q = (B.box p).point
      ((1 - q.1) • (B.box p).coord (B.slideCurve D i q.2) +
        q.1 • (B.box p).coord (D.curve i q.2)) := by
  have h : ∃ p, D.curve i q.2 ∈ (B.box p).nbhd := ⟨p, hp⟩
  rw [unslideSegment, dif_pos h, B.eq_of_mem_nbhd h.choose_spec hp]

lemma unslideSegment_one (t : ℝ) :
    B.unslideSegment D i (1, t) = D.curve i t := by
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    simp [B.unslideSegment_eq D (q := (1, t)) hp, (B.box p).point_coord _ hp]
  · rw [unslideSegment, dif_neg h]

lemma unslideSegment_zero (hi : D.isArc i = true) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    B.unslideSegment D i (0, t) = B.slideCurve D i t := by
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    simp [B.unslideSegment_eq D (q := (0, t)) hp,
      (B.box p).point_coord _ (B.segment_slideCurve_mem D hi ht hp).1]
  · rw [unslideSegment, dif_neg h]
    have hin : t ∈ innerDomain (D.isArc i) :=
      (mem_innerDomain_or_eq_endParam (show t ∈ paramDomain (D.isArc i) by rw [hi]; exact ht)
        ).resolve_right fun ⟨_, b, hb⟩ =>
        h ⟨⟨D.curve i (endParam b), D.isTransverse.end_mem_marked hi b⟩, by
          rw [hb]; exact (B.box _).mem_nbhd⟩
    rw [B.slideCurve_inner D hin, B.slide_eq_self fun p hp => absurd ⟨p, hp⟩ h]

lemma continuousOn_unslideSegment (hi : D.isArc i = true) :
    ContinuousOn (B.unslideSegment D i) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => D.curve i q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (by simpa [hi, paramDomain] using D.isTransverse.continuousOn i :
      ContinuousOn (D.curve i) (Icc 0 1)).comp continuousOn_snd fun q hq => hq.2
  have hs : ContinuousOn (fun q : ℝ × ℝ => B.slideCurve D i q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (by simpa [hi, paramDomain] using (B.contMDiffOn_slideCurve D i).continuousOn :
      ContinuousOn (B.slideCurve D i) (Icc 0 1)).comp continuousOn_snd fun q hq => hq.2
  rintro ⟨u, t⟩ ⟨hu, ht⟩
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    set K := B.box p
    have hev : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (u, t), D.curve i q.2 ∈ K.nbhd :=
      (hc _ ⟨hu, ht⟩).eventually_mem (K.isOpen_nbhd.mem_nhds hp)
    obtain ⟨hsn, hseg⟩ := B.segment_slideCurve_mem D hi ht hp
    have hd : ContinuousWithinAt (fun q : ℝ × ℝ => (1 - q.1) • K.coord (B.slideCurve D i q.2) +
        q.1 • K.coord (D.curve i q.2)) (Icc 0 1 ×ˢ Icc 0 1) (u, t) := by
      have hk : ∀ {x}, x ∈ K.nbhd → ContinuousAt K.coord x := fun hx =>
        (K.contMDiffOn_coord.continuousOn _ hx).continuousAt (K.isOpen_nbhd.mem_nhds hx)
      exact ((continuous_const.sub continuous_fst).continuousWithinAt.smul
        (ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ => B.slideCurve D i q.2) (hk hsn)
          (hs _ ⟨hu, ht⟩))).add
        (continuous_fst.continuousWithinAt.smul (ContinuousAt.comp_continuousWithinAt
          (f := fun q : ℝ × ℝ => D.curve i q.2) (hk hp) (hc _ ⟨hu, ht⟩)))
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun q => K.point
        ((1 - q.1) • K.coord (B.slideCurve D i q.2) + q.1 • K.coord (D.curve i q.2))) ?_
      (hev.mono fun q hq => B.unslideSegment_eq D hq) (B.unslideSegment_eq D hp)
    refine (K.contMDiffOn_point.continuousOn _ (hseg u hu)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hd, ?_⟩)
    filter_upwards [hev, self_mem_nhdsWithin] with q hq hq'
    exact (B.segment_slideCurve_mem D hi hq'.2 hq).2 _ hq'.1
  · have hev : ∀ᶠ y in 𝓝 (D.curve i t), B.slide y = y :=
      (B.exists_box_or_eventually_eq (D.curve i t)).resolve_left h
    have hin : t ∈ innerDomain (D.isArc i) :=
      (mem_innerDomain_or_eq_endParam (show t ∈ paramDomain (D.isArc i) by rw [hi]; exact ht)
        ).resolve_right fun ⟨_, b, hb⟩ =>
        h ⟨⟨D.curve i (endParam b), D.isTransverse.end_mem_marked hi b⟩, by
          rw [hb]; exact (B.box _).mem_nbhd⟩
    refine (hc _ ⟨hu, ht⟩).congr_of_eventuallyEq ?_ (by rw [unslideSegment, dif_neg h])
    have hin' : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (u, t),
        q.2 ∈ innerDomain (D.isArc i) :=
      (continuous_snd.continuousWithinAt (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (x := (u, t))).eventually_mem ((isOpen_innerDomain _).mem_nhds hin)
    filter_upwards [(hc _ ⟨hu, ht⟩).eventually hev, hin'] with q hq hq'
    by_cases h' : ∃ p, D.curve i q.2 ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h'
      rw [B.unslideSegment_eq D hp, B.slideCurve_inner D hq', hq, ← add_smul, sub_add_cancel,
        one_smul, (B.box p).point_coord _ hp]
    · rw [unslideSegment, dif_neg h']

variable {D} in
/-- An arc from a marked point back to it which contracts to that point slides to an arc which is
homotopic with fixed ends, off the marked points, to a path in the boundary. -/
theorem exists_homotopy_slideCurve (hi : D.isArc i = true) {p : S.marked}
    (hp : ∀ b, D.curve i (endParam b) = p) {K : ℝ × ℝ → S.carrier}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = D.curve i t)
    (hK1 : ∀ t ∈ Icc (0 : ℝ) 1, K (1, t) = p)
    (hKe : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = p ∧ K (s, 1) = p) :
    ∃ H : ℝ × ℝ → S.carrier, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = B.slideCurve D i t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ S.boundary) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = B.slideCurve D i 0 ∧ H (s, 1) = B.slideCurve D i 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H q ∉ S.marked := by
  classical
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  set X := B.box p
  have hp0 : X.point 0 = p := by rw [← X.coord_self, X.point_coord _ X.mem_nbhd]
  set Seg : Set S.carrier := (fun y : ℝ => X.point !₂[0, y]) '' Icc (-1) 1
  have hSmem : ∀ y ∈ Icc (-1 : ℝ) 1, !₂[0, y] ∈ X.coord '' X.nbhd := fun y hy =>
    X.mem_image _ (by simp) fun k => by
      fin_cases k
      · simp
      · exact abs_le.2 ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩
  -- the square between the slid arc and the point
  set E : ℝ × ℝ → S.carrier := fun q =>
    if q.1 ≤ 1 / 2 then B.unslideSegment D i (min (2 * q.1) 1, q.2)
    else K (max (2 * q.1 - 1) 0, q.2)
  have hEc : ContinuousOn E Q := by
    refine ContinuousOn.if (fun q hq => ?_)
      ((B.continuousOn_unslideSegment D hi).comp (by fun_prop) fun q hq =>
        ⟨⟨le_min (by linarith [hq.1.1.1]) zero_le_one, min_le_right _ _⟩, hq.1.2⟩)
      (hK.comp (by fun_prop) fun q hq =>
        ⟨⟨le_max_right _ _, max_le (by linarith [hq.1.1.2]) zero_le_one⟩, hq.1.2⟩)
    have h : q.1 = 1 / 2 := frontier_le_subset_eq (f := fun q : ℝ × ℝ => q.1)
      (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hq.2
    norm_num [h]
    rw [B.unslideSegment_one D, hK0 _ hq.1.2]
  have hE0 : ∀ t ∈ Icc (0 : ℝ) 1, E (0, t) = B.slideCurve D i t := fun t ht => by
    simp [E, B.unslideSegment_zero D hi ht]
  have hpS : (p : S.carrier) ∈ Seg := ⟨0, by norm_num, by
    show X.point !₂[0, 0] = _
    exact (congrArg X.point (by ext k; fin_cases k <;> simp)).trans hp0⟩
  have hside : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, E (u, endParam b) ∈ Seg := by
    intro u hu b
    simp only [E]
    split_ifs with h
    · obtain ⟨hn, hc⟩ := B.edgePlace_mem p (endVelocity S (D.curve i) b)
      have hsl : B.slideCurve D i (endParam b) = B.edgePlace p (endVelocity S (D.curve i) b) := by
        rw [B.slideCurve_end D hi]
        congr 1
        exact Subtype.ext (hp b)
      set w := min (2 * u) 1
      have hw : w ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith [hu.1]) zero_le_one, min_le_right _ _⟩
      set a := shiftAngle (differential (𝓡∂ 2) (𝓡 2) X.coord p (endVelocity S (D.curve i) b) 1 /
        differential (𝓡∂ 2) (𝓡 2) X.coord p (endVelocity S (D.curve i) b) 0)
      have ha : a ∈ Ioo (0 : ℝ) (1 / 5) := shiftAngle_mem _
      refine ⟨(1 - w) * a, ⟨by nlinarith [hw.1, hw.2, ha.1], by nlinarith [hw.1, hw.2, ha.1, ha.2]⟩,
        ?_⟩
      rw [B.unslideSegment_eq D (q := (w, endParam b)) (show D.curve i (endParam b) ∈ X.nbhd by
        rw [hp b]; exact X.mem_nbhd)]
      refine congrArg X.point ?_
      simp only [hsl, hp b]
      rw [hc, X.coord_self]
      ext k; fin_cases k <;> simp
    · have hw : max (2 * u - 1) 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (by linarith [hu.2]) zero_le_one⟩
      cases b
      · exact (hKe _ hw).1.symm ▸ hpS
      · exact (hKe _ hw).2.symm ▸ hpS
  have hbot : ∀ t ∈ Icc (0 : ℝ) 1, E (1, t) ∈ Seg := fun t ht => by
    norm_num [E, hK1 t ht]
    exact hpS
  -- the square read from the slid arc round the other three sides
  let b₁ : ℝ → ℝ := fun t => max 0 (min (3 * t) (min 1 (3 - 3 * t)))
  let b₂ : ℝ → ℝ := fun t => max 0 (min (3 * t - 1) 1)
  have hb : ∀ t, b₁ t ∈ Icc (0 : ℝ) 1 ∧ b₂ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans (min_le_left _ _))⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
  have hround : ∀ t ∈ Icc (0 : ℝ) 1, E (b₁ t, b₂ t) ∈ Seg := by
    intro t ht
    rcases le_total t (1 / 3) with h | h
    · have e : b₂ t = endParam false := by
        show max 0 (min (3 * t - 1) 1) = _
        rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
        rfl
      exact e ▸ hside _ (hb t).1 false
    rcases le_total t (2 / 3) with h' | h'
    · have e : b₁ t = 1 := by
        show max 0 (min (3 * t) (min 1 (3 - 3 * t))) = 1
        rw [min_eq_left (show (1 : ℝ) ≤ 3 - 3 * t by linarith),
          min_eq_right (show (1 : ℝ) ≤ 3 * t by linarith), max_eq_right zero_le_one]
      exact e ▸ hbot _ (hb t).2
    · have e : b₂ t = endParam true := by
        show max 0 (min (3 * t - 1) 1) = _
        rw [min_eq_right (by linarith), max_eq_right zero_le_one]
        rfl
      exact e ▸ hside _ (hb t).1 true
  have hb0 : b₁ 0 = 0 ∧ b₂ 0 = 0 ∧ b₁ 1 = 0 ∧ b₂ 1 = 1 := by norm_num [b₁, b₂]
  set Y : ℝ → ℝ := fun t => X.coord (E (b₁ t, b₂ t)) 1
  have hY : ∀ t ∈ Icc (0 : ℝ) 1, Y t ∈ Icc (-1 : ℝ) 1 ∧ E (b₁ t, b₂ t) = X.point !₂[0, Y t] := by
    intro t ht
    obtain ⟨y, hy, hye⟩ := hround t ht
    have e : Y t = y := by
      show X.coord (E (b₁ t, b₂ t)) 1 = y
      rw [← hye, (X.point_mem (hSmem y hy)).2]; simp
    rw [e]
    exact ⟨hy, hye.symm⟩
  set y : ℝ → ℝ := fun t => (1 - t) * Y 0 + t * Y 1
  have hyend : ∀ b, Y (endParam b) ∈ Ioo (0 : ℝ) 1 := fun b => by
    have e : E (b₁ (endParam b), b₂ (endParam b)) = B.slideCurve D i (endParam b) := by
      cases b <;> simp only [endParam, Bool.cond_false, Bool.cond_true, hb0]
      exacts [hE0 0 (by norm_num), hE0 1 (by norm_num)]
    show X.coord _ 1 ∈ _
    rw [e, B.slideCurve_end D hi, show (⟨_, D.isTransverse.end_mem_marked hi b⟩ : S.marked) = p
      from Subtype.ext (hp b), (B.edgePlace_mem p _).2]
    obtain ⟨h1, h2⟩ := shiftAngle_mem (differential (𝓡∂ 2) (𝓡 2) X.coord p
      (endVelocity S (D.curve i) b) 1 / differential (𝓡∂ 2) (𝓡 2) X.coord p
        (endVelocity S (D.curve i) b) 0)
    exact ⟨by simpa using h1, by simpa using h2.trans (by norm_num)⟩
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    (convex_Ioo (0 : ℝ) 1) (hyend false) (hyend true) (sub_nonneg.2 ht.2) ht.1 (by ring)
  set P : ℝ × ℝ → ℝ := fun q =>
    (1 - max (2 * q.1 - 1) 0) * Y q.2 + max (2 * q.1 - 1) 0 * y q.2
  set G : ℝ × ℝ → S.carrier := fun q =>
    if q.1 ≤ 1 / 2 then
      E (min (2 * q.1) 1 * b₁ q.2, (1 - min (2 * q.1) 1) * q.2 + min (2 * q.1) 1 * b₂ q.2)
    else X.point !₂[0, P q]
  have hρ : ∀ q ∈ Q, (min (2 * q.1) 1 * b₁ q.2,
      (1 - min (2 * q.1) 1) * q.2 + min (2 * q.1) 1 * b₂ q.2) ∈ Q := fun q hq => by
    have hw : min (2 * q.1) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by linarith [hq.1.1]) zero_le_one, min_le_right _ _⟩
    exact ⟨⟨mul_nonneg hw.1 (hb q.2).1.1,
      mul_le_one₀ hw.2 (hb q.2).1.1 (hb q.2).1.2⟩,
      (convex_Icc (0 : ℝ) 1) hq.2 (hb q.2).2 (sub_nonneg.2 hw.2) hw.1 (by ring)⟩
  have hP : ∀ q ∈ Q, P q ∈ Icc (-1 : ℝ) 1 := fun q hq => by
    have hy' : y q.2 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(hy _ hq.2).1], (hy _ hq.2).2.le⟩
    have hw : max (2 * q.1 - 1) 0 ≤ 1 := max_le (by linarith [hq.1.2]) zero_le_one
    exact (convex_Icc (-1 : ℝ) 1) (hY _ hq.2).1 hy' (sub_nonneg.2 hw) (le_max_right _ _) (by ring)
  have hYc : ContinuousOn Y (Icc 0 1) := by
    refine (PiLp.continuous_apply 2 _ 1).comp_continuousOn (X.contMDiffOn_coord.continuousOn.comp
      (hEc.comp (by fun_prop) fun t _ => ⟨(hb t).1, (hb t).2⟩) fun t ht => ?_)
    obtain ⟨z, hz, e⟩ := hround t ht
    exact e ▸ (X.point_mem (hSmem z hz)).1
  have hGc : ContinuousOn G Q := by
    refine ContinuousOn.if (fun q hq => ?_)
      ((hEc.comp (by fun_prop) hρ).mono inter_subset_left) (ContinuousOn.mono ?_ inter_subset_left)
    · have h : q.1 = 1 / 2 := frontier_le_subset_eq (f := fun q : ℝ × ℝ => q.1)
        (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hq.2
      norm_num [P, h]
      exact (hY _ hq.1.2).2
    · refine X.contMDiffOn_point.continuousOn.comp ((PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun k => ?_)) fun q hq => hSmem _ (hP q hq)
      fin_cases k
      · simpa using continuousOn_const
      · have hY2 : ContinuousOn (fun q : ℝ × ℝ => Y q.2) Q :=
          hYc.comp continuousOn_snd fun q hq => hq.2
        simp only [P, y]
        simpa [Pi.mul_def, Pi.add_def] using ((by fun_prop : Continuous fun q : ℝ × ℝ =>
          1 - max (2 * q.1 - 1) 0).continuousOn.mul hY2).add
            ((by fun_prop : Continuous fun q : ℝ × ℝ => max (2 * q.1 - 1) 0 *
              ((1 - q.2) * Y 0 + q.2 * Y 1)).continuousOn)
  have hG0 : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = B.slideCurve D i t := fun t ht => by
    simp [G, hE0 t ht]
  have hG1 : ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = X.point !₂[0, y t] := fun t _ => by
    norm_num [G, P]
  have hGe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, G (s, endParam b) = B.slideCurve D i (endParam b) := by
    intro s hs b
    have hbb : b₁ (endParam b) = 0 ∧ b₂ (endParam b) = endParam b := by
      cases b <;> simp [endParam, hb0]
    have hE : E (b₁ (endParam b), b₂ (endParam b)) = B.slideCurve D i (endParam b) := by
      rw [hbb.1, hbb.2]
      exact hE0 _ (by cases b <;> simp [endParam])
    have hyy : y (endParam b) = Y (endParam b) := by cases b <;> simp [y, endParam]
    simp only [G, P, hbb]
    split_ifs with h
    · rw [mul_zero, ← add_mul, sub_add_cancel, one_mul]
      exact hE0 _ (by cases b <;> simp [endParam])
    · rw [hyy, ← add_mul, sub_add_cancel, one_mul,
        ← (hY _ (by cases b <;> simp [endParam])).2, hE]
  -- pushed off the boundary inside the square
  obtain ⟨g, hg, hgi⟩ := exists_inward_family (I := 𝓡∂ 2)
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hGc)
  let c : ℝ × ℝ → ℝ := fun q => q.1 * (1 - q.1) * (q.2 * (1 - q.2))
  have hfix : ∀ q, c q = 0 → g (c q) (G q) = G q := fun q h => by rw [h, hg.map_zero]
  refine ⟨fun q => g (c q) (G q), hg.contMDiff.continuous.comp_continuousOn
      ((by fun_prop : Continuous c).continuousOn.prodMk hGc), fun t ht => ?_, fun t ht => ?_,
    fun s hs => ⟨?_, ?_⟩, fun q hq hm => ?_⟩
  · exact (hfix _ (by simp [c])).trans (hG0 t ht)
  · show g (c (1, t)) (G (1, t)) ∈ S.boundary
    rw [hfix _ (by simp [c]), hG1 t ht]
    obtain ⟨hn, hco⟩ := X.point_mem (hSmem (y t) ⟨by linarith [(hy t ht).1], (hy t ht).2.le⟩)
    exact (X.coord_zero_iff _ hn).1 (by rw [hco]; simp)
  · exact (hfix _ (by simp [c])).trans (hGe s hs false)
  · exact (hfix _ (by simp [c])).trans (hGe s hs true)
  · by_cases h : c q = 0
    · replace hm : G q ∈ S.marked := hfix q h ▸ hm
      obtain ⟨s, t⟩ := q
      simp only [c, mul_eq_zero, sub_eq_zero] at h
      rcases h with (h | h) | (h | h)
      · rw [show s = 0 from h, hG0 t hq.2] at hm
        exact B.slideCurve_notMem_marked D i t hm
      · rw [show s = 1 from h.symm, hG1 t hq.2] at hm
        obtain ⟨hn, hco⟩ := X.point_mem
          (hSmem (y t) ⟨by linarith [(hy t hq.2).1], (hy t hq.2).2.le⟩)
        rw [B.eq_of_mem p _ hm hn, X.coord_self] at hco
        exact (hy t hq.2).1.ne (by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hco)
      · rw [show t = endParam false from h, hGe s hq.1] at hm
        exact B.slideCurve_notMem_marked D i _ hm
      · rw [show t = endParam true from h.symm, hGe s hq.1] at hm
        exact B.slideCurve_notMem_marked D i _ hm
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hgi _ h _ (mem_image_of_mem G hq)) (B.mem_boundary hm)

end Canon.MarkedSurface.ShiftBoxes

end
