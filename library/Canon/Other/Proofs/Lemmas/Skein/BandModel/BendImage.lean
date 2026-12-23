import Canon.Other.Proofs.Lemmas.Skein.BandModel.BendCurve
import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingCube

/-!
# The points of the smoothing at a crossing

Outside the small square of a crossing the two bends of a smoothing run over the crossing chords
with their turns, and inside it over the arcs of the smoothing model. So their points are those of
the two chords outside the square together with the arcs.
-/

noncomputable section

open Set Real

namespace Canon.Skein.BandModel

/-- The turn of a curve that arrives at `P` from outside and continues in the direction `d`: up to
the distance `v` before `P` it is bent into the line of the direction `n`. -/
def turnArc (P d n : Plane) (v : ℝ) : Set Plane :=
  (fun t => P + t • d + (t * (1 - turnCutoff (t / v))) • (-n - d)) '' Icc (-v) 0

/-- A turn run at another speed is the same set of points. -/
lemma image_turn (P W n : Plane) (δ : ℝ) (hW : W ≠ 0) :
    (fun u => P + u • W + (u * (1 - turnCutoff (u / δ))) • (-(‖W‖ • n) - W)) '' Icc (-δ) 0 =
      turnArc P (‖W‖⁻¹ • W) n (δ * ‖W‖) := by
  have hD : 0 < ‖W‖ := norm_pos_iff.2 hW
  have e : Icc (-(δ * ‖W‖)) 0 = (fun u => u * ‖W‖) '' Icc (-δ) 0 := by
    rw [image_mul_right_Icc' _ _ hD]
    simp
  rw [turnArc, e, image_image]
  refine image_congr fun u _ => ?_
  rw [mul_div_mul_right _ _ hD.ne']
  have e₁ : W = ‖W‖ • (‖W‖⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  generalize turnCutoff (u / δ) = c
  generalize hd : ‖W‖⁻¹ • W = d at e₁ ⊢
  generalize hk : ‖W‖ = k at e₁ ⊢
  subst e₁
  module

/-- The time of a piece runs over its whole interval. -/
lemma image_pieceTime {A B σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hlen : σ + ρ < B - A) :
    pieceTime A B σ ρ '' Icc 0 1 = Icc A B := by
  obtain ⟨-, hmono, -⟩ := pieceTime_spec hσ hρ hlen
  have h0 : pieceTime A B σ ρ 0 = A := by rw [pieceTime_start _ _ _ _ (by norm_num)]; ring
  have h1 : pieceTime A B σ ρ 1 = B := by rw [pieceTime_end _ _ _ _ (by norm_num)]; ring
  have hcont : Continuous (pieceTime A B σ ρ) := by
    unfold pieceTime
    have := smoothTransition.continuous
    fun_prop
  refine (Subset.antisymm ?_ ?_)
  · rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨h0.symm.trans_le (hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hτ hτ.1),
      (hmono.monotoneOn hτ (right_mem_Icc.2 zero_le_one) hτ.2).trans_eq h1⟩
  · have := intermediate_value_Icc zero_le_one hcont.continuousOn
    rwa [h0, h1] at this

namespace IsChordData

variable {a b n m : Plane} (h : IsChordData a b n m) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
include h

/-- The points of a turn at the first end of a chord are not inside the circle. -/
lemma le_norm_of_mem_turnArc {x : Plane}
    (hx : x ∈ turnArc a (‖b - a‖⁻¹ • (b - a)) n v) : 3 / 4 ≤ ‖x‖ := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 h.ne.symm
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 hne
  have e := image_turn a (b - a) n (v / ‖b - a‖) hne
  rw [div_mul_cancel₀ _ hD.ne'] at e
  rw [← e] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · simp [h.norm_start]
  have h1 := (h.norm_gt_of_neg (δ := v / ‖b - a‖) one_pos hlt).1
  rw [chordPath_eq_left one_pos (by linarith)] at h1
  refine h1.le.trans_eq (congrArg norm ?_)
  module

include hv hw

/-- The points of a rounded chord are its segment and its two turns. -/
lemma image_chordPath :
    chordPath a b n m (v / ‖b - a‖) (w / ‖b - a‖) ''
        Icc (-(v / ‖b - a‖)) (1 + w / ‖b - a‖) =
      turnArc a (‖b - a‖⁻¹ • (b - a)) n v ∪ turnArc b (‖b - a‖⁻¹ • (a - b)) m w ∪
        (fun t : ℝ => a + t • (b - a)) '' Icc 0 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 h.ne.symm
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 hne
  set δ := v / ‖b - a‖ with hδd
  set ε := w / ‖b - a‖ with hεd
  have hδ : 0 < δ := div_pos hv hD
  have hε : 0 < ε := div_pos hw hD
  have h₁ : ∀ {p q k l : Plane} {x y : ℝ}, IsChordData p q k l → 0 < x → 0 < y →
      chordPath p q k l x y '' Icc (-x) 0 = turnArc p (‖q - p‖⁻¹ • (q - p)) k (x * ‖q - p‖) := by
    intro p q k l x y hd hx hy
    rw [← image_turn _ _ _ _ (sub_ne_zero.2 hd.ne.symm)]
    refine image_congr fun u hu => ?_
    rw [chordPath_eq_left hy (by linarith [hu.2])]
    module
  have h₂ : chordPath a b n m δ ε '' Icc 1 (1 + ε) =
      turnArc b (‖b - a‖⁻¹ • (a - b)) m w := by
    have e := h₁ h.symm hε hδ
    rw [norm_sub_rev a b, div_mul_cancel₀ _ hD.ne'] at e
    rw [← e, show Icc (1 : ℝ) (1 + ε) = (fun u => 1 - u) '' Icc (-ε) 0 by simp, image_image]
    exact image_congr fun u _ => by rw [← chordPath_reverse]; congr 1; ring
  have h₃ : chordPath a b n m δ ε '' Icc 0 1 = (fun t : ℝ => a + t • (b - a)) '' Icc 0 1 :=
    image_congr fun u hu => chordPath_segment hδ hε hu
  rw [← Icc_union_Icc_eq_Icc (show -δ ≤ 0 by linarith) (show (0 : ℝ) ≤ 1 + ε by linarith),
    ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 1 + ε by linarith),
    image_union, image_union, h₁ h hδ hε, h₂, h₃, div_mul_cancel₀ _ hD.ne']
  ac_rfl

end IsChordData

namespace Bend

variable (B : Bend)

/-- The middle part of a bend: the arc of the smoothing model. -/
def core : Set Plane :=
  {x | ∃ p q : ℝ, |p| < B.size ∧ |q| < B.size ∧
    p + q = B.size * smoothingWidth ((p - q) / B.size) ∧ x = B.centre + p • B.dir + q • B.dir'}

/-- The parts of the two halves outside the middle part. -/
def arms : Set Plane :=
  (fun t => B.centre + t • B.dir) '' Icc B.size B.len ∪
    (fun t => B.centre + t • B.dir') '' Icc B.size B.len'

namespace IsValid

variable {B} (h : B.IsValid)
include h

/-- At the first stage the bend runs over its arms and its middle part. -/
lemma image_path : B.path 0 '' Icc 0 1 = B.arms ∪ B.core := by
  obtain ⟨hα, hβ⟩ := h.len_pos
  have hη := h.size_pos
  have h' := h.size_le
  have h'' := h.size_le'
  have hsum : (0 : ℝ) < B.len + B.len' := by linarith
  have hp : B.along '' Icc 0 1 = Icc (-B.len') B.len := by
    refine Subset.antisymm ?_ fun σ hσ => ?_
    · rintro _ ⟨u, hu, rfl⟩
      constructor <;> simp only [along] <;> nlinarith [hu.1, hu.2]
    · refine ⟨(B.len - σ) / (B.len + B.len'), ⟨div_nonneg (by linarith [hσ.2]) hsum.le,
        (div_le_one hsum).2 (by linarith [hσ.1])⟩, ?_⟩
      simp only [along]
      field_simp
      ring
  set w : ℝ → ℝ := fun σ => B.size * smoothingWidth (σ / B.size) with hw
  have hfar : ∀ σ, B.size / 2 ≤ |σ| → w σ = |σ| := fun σ hσ => by
    have e : |σ / B.size| = |σ| / B.size := by rw [abs_div, abs_of_pos hη]
    simp only [hw]
    rw [smoothingWidth_of_half_le_abs (by rw [e, le_div_iff₀ hη]; linarith), e,
      mul_div_cancel₀ _ hη.ne']
  have hnear : ∀ σ, |σ| ≤ w σ ∧ w σ ≤ |σ| + B.size / 2 := fun σ => by
    have e : |σ| = B.size * |σ / B.size| := by
      rw [abs_div, abs_of_pos hη, mul_div_cancel₀ _ hη.ne']
    simp only [hw]
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le_smoothingWidth _) hη.le,
      (mul_le_mul_of_nonneg_left (smoothingWidth_le_abs_add _) hη.le).trans_eq (by ring)⟩
  have e : B.path 0 '' Icc 0 1 = (fun σ => B.centre + ((w σ + σ) / 2) • B.dir +
      ((w σ - σ) / 2) • B.dir') '' Icc (-B.len') B.len := by
    rw [← hp, image_image]
    exact image_congr fun u _ => by simp [path, width, hw]
  rw [e]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    rcases le_or_gt B.size σ with hb | hb
    · refine .inl (.inl ⟨σ, ⟨hb, hσ.2⟩, ?_⟩)
      have he := hfar σ (by rw [abs_of_pos (by linarith)]; linarith)
      rw [abs_of_pos (by linarith)] at he
      simp [he]
    rcases le_or_gt σ (-B.size) with hb' | hb'
    · refine .inl (.inr ⟨-σ, ⟨by linarith, by linarith [hσ.1]⟩, ?_⟩)
      have he := hfar σ (by rw [abs_of_neg (by linarith)]; linarith)
      rw [abs_of_neg (by linarith)] at he
      simp only [he]
      rw [show (-σ + σ) / 2 = 0 by ring, show (-σ - σ) / 2 = -σ by ring]
      simp
    refine .inr ⟨_, _, ?_, ?_, ?_, rfl⟩
    rotate_right
    · rw [show (w σ + σ) / 2 + (w σ - σ) / 2 = w σ by ring,
        show (w σ + σ) / 2 - (w σ - σ) / 2 = σ by ring]
    all_goals
      obtain ⟨n1, n2⟩ := hnear σ
      rcases le_or_gt (B.size / 2) |σ| with hs | hs
      · have he := hfar σ hs
        rw [abs_lt]
        rcases abs_cases σ with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at he <;> constructor <;> linarith
      · rw [abs_lt] at hs ⊢
        rcases abs_cases σ with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at n1 n2 <;> constructor <;> linarith
  · rintro x ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨p, q, hp', hq', he, rfl⟩)
    · refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, ?_⟩
      have he := hfar t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
      rw [abs_of_pos (by linarith [ht.1])] at he
      simp [he]
    · refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      have he := hfar (-t) (by rw [abs_neg, abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
      rw [abs_neg, abs_of_pos (by linarith [ht.1])] at he
      simp [he]
    · rw [abs_lt] at hp' hq'
      refine ⟨p - q, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [hw, ← he]
      rw [show (p + q + (p - q)) / 2 = p by ring, show (p + q - (p - q)) / 2 = q by ring]

variable {n m : Plane} {v w : ℝ} (hn : ‖B.dir‖ = 1) (hm : ‖B.dir'‖ = 1) (hv : 0 < v) (hw : 0 < w)
include hn hm hv hw

/-- At the first stage the curve runs over its turns, its arms and its middle part. -/
lemma image_curve (n m : Plane) :
    B.curve n m v w 0 '' Icc 0 1 =
      turnArc B.start (-B.dir) n v ∪ turnArc B.finish (-B.dir') m w ∪ (B.arms ∪ B.core) := by
  obtain ⟨hα, hβ⟩ := h.len_pos
  have hs : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hδ, eδ⟩ := h.turnTime_spec hs hv
  obtain ⟨hε, eε⟩ := h.symm.turnTime_spec hs hw
  have hV : ∀ {C : Bend}, C.IsValid → ‖C.dir‖ = 1 → C.startVel 0 ≠ 0 ∧
      ‖C.startVel 0‖⁻¹ • C.startVel 0 = -C.dir := fun {C} hC h1 => by
    obtain ⟨hα, hβ⟩ := hC.len_pos
    refine ⟨hC.startVel_ne_zero hs, ?_⟩
    have e : C.startVel 0 = -(C.len + C.len') • C.dir := by simp [startVel]
    rw [e, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), smul_smul,
      mul_neg, inv_mul_cancel₀ (by linarith), neg_one_smul]
  have h₁ : ∀ {C : Bend} {k l : Plane} {x y : ℝ}, C.IsValid → ‖C.dir‖ = 1 → 0 < x → 0 < y →
      C.turnedPath k l x y 0 '' Icc (-x) 0 = turnArc C.start (-C.dir) k (x * ‖C.startVel 0‖) := by
    intro C k l x y hC h1 hx hy
    obtain ⟨hne, e⟩ := hV hC h1
    rw [← e, ← image_turn _ _ _ _ hne]
    refine image_congr fun u hu => ?_
    rw [turnedPath, hC.path_eq_start 0 (hC.size_le_along hu.2),
      turnCutoff_of_ge (x := (1 - u) / y) (by rw [le_div_iff₀ hy]; linarith [hu.2])]
    simp
  set δ := B.turnTime v 0
  set ε := B.reverse.turnTime w 0
  have h₂ : B.turnedPath n m δ ε 0 '' Icc 1 (1 + ε) = turnArc B.finish (-B.dir') m w := by
    have e := h₁ (k := m) (l := n) h.symm hm hε hδ
    rw [eε] at e
    rw [show B.finish = B.reverse.start from rfl, show B.dir' = B.reverse.dir from rfl, ← e,
      show Icc (1 : ℝ) (1 + ε) = (fun u => 1 - u) '' Icc (-ε) 0 by simp, image_image]
    exact image_congr fun u _ => by rw [← turnedPath_reverse, sub_sub_cancel]
  have h₃ : B.turnedPath n m δ ε 0 '' Icc 0 1 = B.arms ∪ B.core := by
    rw [← h.image_path]
    exact image_congr fun u hu =>
      turnedPath_eq_path hδ hε (by linarith [hu.1]) (by linarith [hu.2])
  show (fun τ => B.turnedPath n m δ ε 0 (pieceTime (-δ) (1 + ε) δ ε τ)) '' Icc 0 1 = _
  rw [← image_image (B.turnedPath n m δ ε 0) (pieceTime (-δ) (1 + ε) δ ε),
    image_pieceTime hδ hε (by linarith),
    ← Icc_union_Icc_eq_Icc (show -δ ≤ 0 by linarith) (show (0 : ℝ) ≤ 1 + ε by linarith),
    ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 1 + ε by linarith),
    image_union, image_union, h₁ h hn hδ hε, h₂, h₃, eδ]
  ac_rfl

end IsValid

end Bend

namespace CrossingBox

variable (B : CrossingBox)

/-- The crossing with the second chord run backwards. -/
def flip : CrossingBox := { B with dir' := -B.dir' }

/-- The bend at the crossing from `P` in the direction `d` to `Q` in the direction `d'`. -/
def bend (P Q d d' : Plane) : Bend := ⟨B.centre, d, d', ‖P - B.centre‖, ‖Q - B.centre‖, B.size⟩

/-- Running the second chord backwards turns its coordinate round. -/
lemma chart_flip (q : Plane) : B.flip.chart q = B.chart !₂[q 0, -q 1] := by
  simp [chart, flip]

/-- The square does not see the direction of the second chord. -/
lemma square_flip : B.flip.square = B.square := by
  have hmem : ∀ q : Plane, (∀ i, |q i| < B.size) → ∀ i, |(!₂[q 0, -q 1] : Plane) i| < B.size :=
    fun q hq i => by
      have h0 := hq 0
      have h1 := hq 1
      fin_cases i <;> simp [h0, h1]
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨q, hq, rfl⟩
  · exact ⟨_, hmem q hq, (B.chart_flip q).symm⟩
  · exact ⟨_, hmem q hq, by simp [chart, flip]⟩

/-- Running the second chord backwards exchanges the smoothings. -/
lemma arcs_flip : B.flip.arcs smoothingModelB = B.arcs smoothingModelA := by
  simp only [arcs]
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨p, ⟨hp, hbox⟩, rfl⟩ <;>
    refine ⟨!₂[p 0, -1 * p 1, p 2], ⟨?_, mem_modelBox_reflect (.inr rfl) hbox⟩, ?_⟩
  · exact (reflect_models p).2.1.2 hp
  · simp [chart, flip]
  · exact (reflect_models p).2.2.2 hp
  · simp [chart, flip]

variable {B} {P P' Q Q' : Plane} (hB : B.IsValid P P' Q Q')
include hB

/-- The crossing with the second chord run backwards is valid. -/
lemma IsValid.flip : B.flip.IsValid P P' Q' Q := by
  refine ⟨hB.norm_dir, by simp [CrossingBox.flip, hB.norm_dir'], ?_, hB.size_pos, hB.near,
    hB.flat_lt, hB.arm_start, hB.arm_finish, ?_, hB.arm_start'⟩
  · intro h0
    refine hB.indep ?_
    simp only [area, CrossingBox.flip, PiLp.neg_apply] at h0 ⊢
    linarith
  · simpa [IsArm, CrossingBox.flip] using hB.arm_finish'

variable {n n' m m' : Plane} {v v' w w' : ℝ}

/-- The square is inside the circle. -/
lemma IsValid.norm_lt_of_mem_square {x : Plane} (hx : x ∈ B.square) : ‖x‖ < 3 / 4 := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine (hB.norm_chart_le q).trans_lt ?_
  linarith [hB.near, hB.flat_lt, hq 0, hq 1, hB.size_pos]

omit hB in
/-- A bend between two arms of the crossing is valid and joins their ends. -/
lemma isValid_bend {d d' : Plane} (hP : B.IsArm P d) (hQ : B.IsArm Q d') (h0 : 0 < B.size)
    (hd : area d d' ≠ 0) (hc : ‖B.centre‖ < 3 / 4) (nP : ‖P‖ = 3 / 4) (nQ : ‖Q‖ = 3 / 4) :
    (B.bend P Q d d').IsValid ∧ (B.bend P Q d d').start = P ∧ (B.bend P Q d d').finish = Q := by
  have e₁ : (B.bend P Q d d').start = P := hP.1.symm
  have e₂ : (B.bend P Q d d').finish = Q := hQ.1.symm
  refine ⟨⟨h0, ?_, ?_, hd, hc, by rw [e₁, nP], by rw [e₂, nQ]⟩, e₁, e₂⟩ <;> simp only [bend]
  · linarith [hP.2]
  · linarith [hQ.2]

/-- The segment between opposite arms, outside the square, is the two arms. -/
lemma IsValid.segment_diff_square :
    (fun t => P + t • (P' - P)) '' Icc (0 : ℝ) 1 \ B.square =
      (fun t => B.centre + t • (-B.dir)) '' Icc B.size ‖P - B.centre‖ ∪
        (fun t => B.centre + t • B.dir) '' Icc B.size ‖P' - B.centre‖ := by
  set α := ‖P - B.centre‖
  set γ := ‖P' - B.centre‖
  obtain ⟨hP, hα⟩ := hB.arm_start
  obtain ⟨hP', hγ⟩ := hB.arm_finish
  have hη := hB.size_pos
  have hsum : (0 : ℝ) < α + γ := by linarith
  have hseg : (fun t => P + t • (P' - P)) '' Icc (0 : ℝ) 1 =
      (fun r => B.centre + r • B.dir) '' Icc (-α) γ := by
    have e : Icc (-α) γ = (fun t => -α + t * (α + γ)) '' Icc 0 1 := by
      refine Subset.antisymm (fun r hr => ?_) ?_
      · exact ⟨(r + α) / (α + γ), ⟨div_nonneg (by linarith [hr.1]) hsum.le,
          (div_le_one hsum).2 (by linarith [hr.2])⟩, by field_simp; ring⟩
      · rintro _ ⟨t, ht, rfl⟩
        constructor <;> nlinarith [ht.1, ht.2]
    rw [e, image_image]
    refine image_congr fun t _ => ?_
    rw [hP, hP']
    module
  have hsq : ∀ r : ℝ, B.centre + r • B.dir ∈ B.square ↔ |r| < B.size := by
    intro r
    constructor
    · rintro ⟨q, hq, e⟩
      rw [show B.centre + r • B.dir = B.chart !₂[r, 0] by simp [chart]] at e
      simpa [hB.chart_injective e] using hq 0
    · exact fun hr => ⟨!₂[r, 0], fun i => by fin_cases i <;> simp [hr, hη], by simp [chart]⟩
  rw [hseg]
  ext x
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hx⟩
    rw [hsq, not_lt, le_abs] at hx
    rcases hx with hx | hx
    · exact .inr ⟨r, ⟨hx, hr.2⟩, rfl⟩
    · exact .inl ⟨-r, ⟨hx, by linarith [hr.1]⟩, by simp⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩, ?_⟩
      simp only [smul_neg, ← neg_smul]
      rw [hsq, abs_neg]
      exact not_lt.2 (ht.1.trans (le_abs_self t))
    · refine ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩, ?_⟩
      rw [hsq]
      exact not_lt.2 (ht.1.trans (le_abs_self t))

/-- The arcs of the second smoothing are the middle parts of its two bends. -/
lemma IsValid.arcs_eq :
    B.arcs smoothingModelB =
      (B.bend P Q (-B.dir) (-B.dir')).core ∪ (B.bend P' Q' B.dir B.dir').core := by
  have hη := hB.size_pos
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨hp, hbox⟩, rfl⟩
    have hh := (mem_smoothingModelB_iff.1 hp).1
    have hb : ∀ i, |B.size * p i| < B.size := fun i => by
      rw [abs_mul, abs_of_pos hη]
      exact mul_lt_of_lt_one_right hη (hbox i)
    rcases abs_cases (p 0 + p 1) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at hh
    · refine .inr ⟨B.size * p 0, B.size * p 1, hb 0, hb 1, ?_, by simp [chart, bend]⟩
      simp only [bend]
      rw [← mul_sub, mul_div_cancel_left₀ _ hη.ne', ← hh]
      ring
    · refine .inl ⟨-(B.size * p 0), -(B.size * p 1), by simpa [bend] using hb 0,
        by simpa [bend] using hb 1, ?_, by simp [chart, bend]⟩
      simp only [bend]
      rw [show -(B.size * p 0) - -(B.size * p 1) = B.size * -(p 0 - p 1) by ring,
        mul_div_cancel_left₀ _ hη.ne',
        show smoothingWidth (-(p 0 - p 1)) = smoothingWidth (p 0 - p 1) by
          rw [smoothingWidth, smoothingWidth, neg_sq],
        ← hh]
      ring
  · rintro _ (⟨x, y, hx, hy, he, rfl⟩ | ⟨x, y, hx, hy, he, rfl⟩) <;> simp only [bend] at hx hy he ⊢
    · refine ⟨!₂[-x / B.size, -y / B.size, 0], ⟨mem_smoothingModelB_iff.2 ⟨?_, by simp⟩, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show -x / B.size - -y / B.size = -((x - y) / B.size) by ring,
          show smoothingWidth (-((x - y) / B.size)) = smoothingWidth ((x - y) / B.size) by
            rw [smoothingWidth, smoothingWidth, neg_sq],
          show -x / B.size + -y / B.size = -((x + y) / B.size) by ring, he, abs_neg,
          mul_div_cancel_left₀ _ hη.ne', abs_of_pos (smoothingWidth_pos _)]
      · intro i
        fin_cases i <;> simp [abs_div, abs_of_pos hη, div_lt_one hη, hx, hy]
      · simp [chart, mul_div_cancel₀ _ hη.ne']
    · refine ⟨!₂[x / B.size, y / B.size, 0], ⟨mem_smoothingModelB_iff.2 ⟨?_, by simp⟩, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← sub_div, ← add_div, he, mul_div_cancel_left₀ _ hη.ne',
          abs_of_pos (smoothingWidth_pos _)]
      · intro i
        fin_cases i <;> simp [abs_div, abs_of_pos hη, div_lt_one hη, hx, hy]
      · simp [chart, mul_div_cancel₀ _ hη.ne']

variable (hd : IsChordData P P' n n') (hd' : IsChordData Q Q' m m') (hv : 0 < v) (hv' : 0 < v')
  (hw : 0 < w) (hw' : 0 < w')
include hd hd' hv hv' hw hw'

/-- The bends of the second smoothing run over the two chords outside the square and over the arcs
of the smoothing inside. -/
theorem IsValid.image_bends :
    (B.bend P Q (-B.dir) (-B.dir')).curve n m v w 0 '' Icc 0 1 ∪
        (B.bend P' Q' B.dir B.dir').curve n' m' v' w' 0 '' Icc 0 1 =
      (chordPath P P' n n' (v / ‖P' - P‖) (v' / ‖P' - P‖) ''
          Icc (-(v / ‖P' - P‖)) (1 + v' / ‖P' - P‖) ∪
        chordPath Q Q' m m' (w / ‖Q' - Q‖) (w' / ‖Q' - Q‖) ''
          Icc (-(w / ‖Q' - Q‖)) (1 + w' / ‖Q' - Q‖)) \ B.square ∪
        B.arcs smoothingModelB := by
  have hη := hB.size_pos
  have hc : ‖B.centre‖ < 3 / 4 := by linarith [hB.near, hB.flat_lt]
  have hi : area (-B.dir) (-B.dir') ≠ 0 := by
    intro h0; refine hB.indep ?_; simp only [area, PiLp.neg_apply] at h0 ⊢; linarith
  obtain ⟨hC, e₁, e₂⟩ := isValid_bend hB.arm_start hB.arm_start' hη hi hc hd.norm_start
    hd'.norm_start
  obtain ⟨hC', e₁', e₂'⟩ := isValid_bend hB.arm_finish hB.arm_finish' hη hB.indep hc
    hd.norm_finish hd'.norm_finish
  -- the directions of the chords
  have hdir : ∀ {X X' u : Plane}, ‖u‖ = 1 → B.IsArm X (-u) → B.IsArm X' u →
      ‖X' - X‖⁻¹ • (X' - X) = u ∧ ‖X' - X‖⁻¹ • (X - X') = -u := fun {X X' u} hu hX hX' => by
    have e : X' - X = (‖X - B.centre‖ + ‖X' - B.centre‖) • u := by
      calc X' - X
          = (B.centre + ‖X' - B.centre‖ • u) - (B.centre + ‖X - B.centre‖ • -u) := by
            rw [← hX.1, ← hX'.1]
        _ = _ := by module
    have hpos : 0 < ‖X - B.centre‖ + ‖X' - B.centre‖ := by linarith [hX.2, hX'.2]
    have h₁ : ‖X' - X‖⁻¹ • (X' - X) = u := by
      rw [e, norm_smul, hu, mul_one, Real.norm_of_nonneg hpos.le, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    exact ⟨h₁, by rw [← neg_sub X' X, smul_neg, h₁]⟩
  obtain ⟨f₁, f₁'⟩ := hdir hB.norm_dir hB.arm_start hB.arm_finish
  obtain ⟨f₂, f₂'⟩ := hdir hB.norm_dir' hB.arm_start' hB.arm_finish'
  have out : ∀ {X X' k l : Plane} {r : ℝ}, IsChordData X X' k l →
      ∀ x ∈ turnArc X (‖X' - X‖⁻¹ • (X' - X)) k r, x ∉ B.square := fun hX x hx hsq =>
    (hB.norm_lt_of_mem_square hsq).not_ge (hX.le_norm_of_mem_turnArc hx)
  have t₁ := out (r := v) hd
  have t₁' := out (r := v') hd.symm
  have t₂ := out (r := w) hd'
  have t₂' := out (r := w') hd'.symm
  rw [f₁] at t₁
  rw [f₂] at t₂
  rw [norm_sub_rev P P', f₁'] at t₁'
  rw [norm_sub_rev Q Q', f₂'] at t₂'
  have keep : ∀ {S : Set Plane}, (∀ x ∈ S, x ∉ B.square) → S \ B.square = S := fun hS =>
    sdiff_eq_left.2 (Set.disjoint_left.2 hS)
  have hswap : IsValid ⟨B.centre, B.dir', B.dir, B.size, B.flat⟩ Q Q' P P' := by
    refine ⟨hB.norm_dir', hB.norm_dir, ?_, hη, hB.near, hB.flat_lt, hB.arm_start', hB.arm_finish',
      hB.arm_start, hB.arm_finish⟩
    intro h0; refine hB.indep ?_; simp only [area] at h0 ⊢; linarith
  have hsquare : (⟨B.centre, B.dir', B.dir, B.size, B.flat⟩ : CrossingBox).square = B.square := by
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨q, hq, rfl⟩ <;>
      refine ⟨!₂[q 1, q 0], fun i => by fin_cases i <;> simp [hq 0, hq 1], ?_⟩ <;>
      simp [chart] <;> abel
  have s₂ := hswap.segment_diff_square
  rw [hsquare] at s₂
  rw [hC.image_curve (by simp [bend, hB.norm_dir]) (by simp [bend, hB.norm_dir']) hv hw,
    hC'.image_curve (by simpa [bend] using hB.norm_dir) (by simpa [bend] using hB.norm_dir') hv'
      hw', e₁, e₂, e₁', e₂', hd.image_chordPath hv hv', hd'.image_chordPath hw hw', f₁, f₁', f₂,
    f₂', union_sdiff_distrib, union_sdiff_distrib, union_sdiff_distrib, union_sdiff_distrib,
    union_sdiff_distrib, keep t₁, keep t₁', keep t₂, keep t₂', hB.segment_diff_square, s₂,
    hB.arcs_eq]
  simp only [Bend.arms, bend, neg_neg]
  ac_rfl

end CrossingBox

end Canon.Skein.BandModel
