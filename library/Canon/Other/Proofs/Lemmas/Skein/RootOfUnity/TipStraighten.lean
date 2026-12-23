import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipTriple

/-!
# Straightening a smoothed tip

A smoothed tip is isotopic to a straight tip by the sum of the steps, with the angles of the legs
turned along with the direction. Against the standard tip this makes `-1`, `0` or `1` turns.

## Main definitions

* `Canon.Skein.ShellTip.turnCount`: the turns from a step to another.

## Main results

* `Canon.Skein.ShellTip.mk_smoothTip`
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space)

/-- The turns that the framing of a tip by `v` makes when it is turned to a tip by `w` on the
short way, against the standard tip by `w`. -/
def turnCount (v w : ℝ × ℝ) : ℤ :=
  if (0 < v.2 ↔ 0 < w.2) then 0 else if 0 < v.1 * w.2 - v.2 * w.1 then 1 else -1

lemma stepAngle_mem_of_pos {w : ℝ × ℝ} (h : 0 < w.2) : stepAngle w ∈ Ioo 0 π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun e => ?_,
    Complex.arg_lt_pi_iff.2 (.inr h.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 e.symm).2
  simp at this
  linarith

lemma stepAngle_mem_of_neg {w : ℝ × ℝ} (h : w.2 < 0) : stepAngle w ∈ Ioo (-π) 0 :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h⟩

lemma tipFrame_add_two_pi (φ a t : ℝ) (m : ℤ) :
    tipFrame (φ + m * (2 * π)) a t = tipFrame φ a t := by
  simp [tipFrame, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma tipFrame_angle_add_two_pi (φ a t : ℝ) (m : ℤ) :
    tipFrame φ (a + m * (2 * π)) t = tipFrame φ a t := by
  simp [tipFrame, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The smoothed tip straightened all the way. -/
lemma smoothTip_one (p : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) :
    smoothTip (p + (1 / 2 : ℝ) • v) u v e 1 =
      straightTip p (turnedStep u v e 1) (smoothDir u v e 1)
        (legAngle (firstAngle v + stepTurn v (turnedStep u v e 1))
          (-stepAngle v - stepTurn v (turnedStep u v e 1))) := by
  refine congrArg (fun γ => tipArc γ _ _) (funext fun t => ?_)
  simp [gridPoint, smoothCoord, turnedStep]
  module

/-- The legs of a straightened smoothed tip are framed along the core. -/
lemma isLegFraming_smoothTip (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r : ℝ) :
    IsLegFraming (smoothDir u v e r) (legAngle (firstAngle v + stepTurn v (turnedStep u v e r))
      (-stepAngle v - stepTurn v (turnedStep u v e r))) := by
  refine isLegFraming_legAngle ?_ ?_
  · rw [smoothDir, firstAngle]; split_ifs <;> simp
  · rw [smoothDir]; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {𝕜 : Type*} [CommRing 𝕜] {A : 𝕜ˣ}
  {ι : Torus × openUnitInterval → M} {C : Set (TangentBundle I M)}
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hs hi ho

/-- Straight tips whose leg angles differ by whole turns: the difference of the turns counts. -/
lemma mk_legAngle_shift {p w : ℝ × ℝ} {φ ρ a b : ℝ} (hw : IsStep w) (hρ : 0 < ρ)
    (hdir : w = (ρ * cos φ, ρ * sin φ)) (hhalf : ∃ n : ℤ, w.2 = n + 1 / 2)
    (hb : cos (b + φ) = 1) {i j : ℤ} (hk : i - j = 0 ∨ i - j = 1 ∨ i - j = -1)
    {L L' : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι
      (straightTip p w φ (legAngle (a + i * (2 * π)) (b + j * (2 * π))) t)) L)
    (hL' : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι
      (straightTip p w φ (legAngle a b) t)) L') :
    SkeinModule.mk o 𝕜 A L = (((-A ^ 3) ^ (i - j) : 𝕜ˣ) : 𝕜) • SkeinModule.mk o 𝕜 A L' := by
  set θ : ℝ → ℝ := fun t => legAngle (a + i * (2 * π)) (b + j * (2 * π)) t + (-i : ℤ) * (2 * π)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_legAngle _ _).add contDiff_const
  have hLθ : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (straightTip p w φ θ t)) L := by
    simpa only [straightTip, tipArc, θ, tipFrame_angle_add_two_pi] using hL
  have hlow : ∀ t, t ≤ -2 → θ t = legAngle a b t := fun t ht => by
    simp only [θ, legAngle_of_le_neg_two _ _ ht]; push_cast; ring
  have hhigh : ∀ t, 2 ≤ t → θ t = b - ((i - j : ℤ) : ℝ) * (2 * π) := fun t ht => by
    simp only [θ, legAngle_of_two_le _ _ ht]; push_cast; ring
  rcases hk with hk | hk | hk <;> rw [hk] at hhigh ⊢
  · have : SkeinModule.mk o 𝕜 A L = SkeinModule.mk o 𝕜 A L' :=
      mk_eq_mk_of_angle hs hi ho (by norm_num) (by norm_num) hw hρ hdir hθ (contDiff_legAngle a b)
        (fun t ht => by
          rcases le_abs.1 ht with h | h
          · rw [hhigh t (by linarith), legAngle_of_two_le _ _ (by linarith)]; simp
          · exact hlow t (by linarith)) hLθ hL'
    simp [this]
  · rw [mk_legTurn hs hi ho (b := b) hw hρ hdir hhalf (contDiff_legAngle a b) hθ hb hlow
      (fun t ht => ⟨legAngle_of_two_le a b ht, by rw [hhigh t ht]; simp⟩) hL' hLθ]
    simp
  · rw [mk_legTurn hs hi ho (b := b + 2 * π) hw hρ hdir hhalf hθ (contDiff_legAngle a b)
      (by rw [show b + 2 * π + φ = b + φ + 2 * π by ring, cos_add_two_pi]; exact hb)
      (fun t ht => (hlow t ht).symm)
      (fun t ht => ⟨by rw [hhigh t ht]; simp, by rw [legAngle_of_two_le a b ht]; ring⟩) hLθ hL',
      smul_smul]
    rw [show (-(A : 𝕜) ^ 3) = ((-A ^ 3 : 𝕜ˣ) : 𝕜) by simp, ← Units.val_mul, zpow_neg_one,
      inv_mul_cancel, Units.val_one, one_smul]

/-- **Straightening.** A smoothed tip has the class of the standard tip by the sum of the steps,
times `-A³` to the number of its turns. -/
theorem mk_smoothTip {u : ℤ × ℤ} {p v : ℝ × ℝ} {e : ℤ} (h : IsCross u v)
    (he : e = 1 ∨ e = -1) {w : ℝ × ℝ} (hw : w = turnedStep u v e 1) (hstep : IsStep w)
    {L L' : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3
      (fun t => shellFramed I ι (smoothTip (p + (1 / 2 : ℝ) • v) u v e 0 t)) L)
    (hL' : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p w t)) L') :
    SkeinModule.mk o 𝕜 A L =
      (((-A ^ 3) ^ turnCount v w : 𝕜ˣ) : 𝕜) • SkeinModule.mk o 𝕜 A L' := by
  set c := p + (1 / 2 : ℝ) • v with hc
  have hd : ∀ x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι x) :=
    fun x => (ho x).bijective.injective
  -- the straightening
  set β : ℝ × ℝ → Space × Space := fun q => smoothTip c u v e (smoothTransition q.1) q.2
  have hr : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hT : ContDiff ℝ ∞ fun s : ℝ => stepTurn v (turnedStep u v e (smoothTransition s)) :=
    (h.contDiff_stepTurn he).comp smoothTransition.contDiff
  have hβ : ContDiff ℝ ∞ β := by
    refine contDiff_tipArc
      (γ := fun s t => gridPoint c u v (smoothCoord e (smoothTransition s) t))
      (f := fun s => smoothDir u v e (smoothTransition s))
      (θ := fun s t => legAngle (firstAngle v + stepTurn v (turnedStep u v e (smoothTransition s)))
        (-stepAngle v - stepTurn v (turnedStep u v e (smoothTransition s))) t) ?_ ?_ ?_
    · exact (contDiff_gridPoint c u v).comp ((contDiff_smoothCoord e).comp
        ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    · exact contDiff_const.add hT
    · exact ((contDiff_const.add (hT.comp contDiff_fst)).mul
        (smoothTransition.contDiff.comp (contDiff_snd.neg.sub contDiff_const))).add
        ((contDiff_const.sub (hT.comp contDiff_fst)).mul
          (smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)))
  have hsame : ∀ s t, (3 : ℝ) - 1 / 4 ≤ |t| →
      shellPoint (β (s, t)).1 = shellPoint (β (0, t)).1 ∧ (β (s, t)).2 = (β (0, t)).2 := by
    intro s t ht
    refine ⟨congrArg shellPoint ?_, ?_⟩
    · show (!₂[_, _, legHeight t] : Space) = !₂[_, _, legHeight t]
      rcases le_abs.1 ht with h1 | h1
      · simp [smoothCoord_of_ge e _ (show 1 ≤ t by linarith),
          progress_of_ge (show 2 ≤ t by linarith)]
      · simp [smoothCoord_of_le e _ (show t ≤ -1 by linarith),
          progress_of_le (show t ≤ -2 by linarith)]
    · exact ((isLegFraming_smoothTip u v e _).tipFrame_eq (by linarith)).trans
        ((isLegFraming_smoothTip u v e _).tipFrame_eq (by linarith)).symm
  have htip : ∀ s, IsTip 3 fun t => β (s, t) := fun s => isTip_smoothTip h he (hr s)
  have hfam := isArcFamily_tip hs hi hd (by norm_num) (by norm_num) hβ htip hsame
  have h0 : ∀ t, β (0, t) = smoothTip c u v e 0 t := fun t => by simp [β]
  have h1 : ∀ t, β (1, t) = smoothTip c u v e 1 t := fun t => by simp [β]
  obtain ⟨L₁, hL₁⟩ := (hfam.isArc 0).exists_holdsArc (hfam.isArc 1) (by simpa [h0] using hL)
    fun σ hσ => hfam.ends 1 σ hσ
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (hfam.isIsotopic (by simpa [h0] using hL) hL₁)]
  -- the straight tip against the standard one
  obtain ⟨ρ, hρ, hpol⟩ := h.exists_smoothDir he 1
  rw [← hw] at hpol
  set Δ := stepTurn v (turnedStep u v e 1) with hΔdef
  obtain ⟨n, hn⟩ := h.half
  have hhalf : ∃ n : ℤ, w.2 = n + 1 / 2 := ⟨n + e * u.2, by
    rw [hw]; simp [turnedStep, dir, hn]; ring⟩
  have hpolw := step_eq w
  set N := ‖(⟨w.1, w.2⟩ : ℂ)‖
  have hN : 0 < N := norm_pos_iff.2 fun h0 =>
    hstep.ne_zero (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))
  have e1 : ρ * cos (smoothDir u v e 1) = N * cos (stepAngle w) :=
    (congrArg Prod.fst hpol).symm.trans (congrArg Prod.fst hpolw)
  have e2 : ρ * sin (smoothDir u v e 1) = N * sin (stepAngle w) :=
    (congrArg Prod.snd hpol).symm.trans (congrArg Prod.snd hpolw)
  have hρN : ρ = N := by
    have : ρ ^ 2 = N ^ 2 := by
      linear_combination (ρ * cos (smoothDir u v e 1) + N * cos (stepAngle w)) * e1 +
        (ρ * sin (smoothDir u v e 1) + N * sin (stepAngle w)) * e2 -
        ρ ^ 2 * sin_sq_add_cos_sq (smoothDir u v e 1) + N ^ 2 * sin_sq_add_cos_sq (stepAngle w)
    exact (pow_left_inj₀ hρ.le hN.le two_ne_zero).1 this
  obtain ⟨m, hm⟩ := (cos_eq_one_iff (smoothDir u v e 1 - stepAngle w)).1 (by
    rw [cos_sub, mul_left_cancel₀ hρ.ne' (e1.trans (by rw [hρN])),
      mul_left_cancel₀ hρ.ne' (e2.trans (by rw [hρN]))]
    linear_combination sin_sq_add_cos_sq (stepAngle w))
  have hφ : smoothDir u v e 1 = stepAngle w + m * (2 * π) := by linarith
  have hdirv : smoothDir u v e 1 = stepAngle v + Δ := rfl
  -- the range of the turn
  have hdet : v.1 * w.2 - v.2 * w.1 = -(1 * e) * ((u.1 : ℝ) * v.2 - u.2 * v.1) := by
    rw [hw, det_turnedStep]
  have hDet0 : v.1 * w.2 - v.2 * w.1 ≠ 0 := by
    rw [hdet]
    refine mul_ne_zero ?_ h.det_pos.ne'
    rcases he with rfl | rfl <;> norm_num
  have hnorm := Complex.normSq_pos.2 h.ne_zero
  have hΔpos : 0 < v.1 * w.2 - v.2 * w.1 → Δ ∈ Ioo 0 π := fun hp => by
    have him : 0 < (stepQuot v (turnedStep u v e 1)).im := by
      rw [← hw, im_stepQuot]; exact div_pos hp hnorm
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h0 => ?_,
      Complex.arg_lt_pi_iff.2 (.inr him.ne')⟩
    linarith [(Complex.arg_eq_zero_iff.1 h0.symm).2]
  have hΔneg : v.1 * w.2 - v.2 * w.1 < 0 → Δ ∈ Ioo (-π) 0 := fun hp => by
    have him : (stepQuot v (turnedStep u v e 1)).im < 0 := by
      rw [← hw, im_stepQuot]; exact div_neg_of_neg_of_pos hp hnorm
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 him⟩
  have hv2 : v.2 ≠ 0 := fun h0 => by
    have : ((2 * n + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 this
    omega
  have hw2 : w.2 ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := hhalf
    have : ((2 * k + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 this
    omega
  have hmrange : ∀ {lo hi : ℤ}, lo * (2 * π) < m * (2 * π) → (m : ℝ) * (2 * π) < hi * (2 * π) →
      lo < m ∧ m < hi := fun h1 h2 =>
    ⟨by exact_mod_cast (mul_lt_mul_iff_left₀ two_pi_pos).1 h1,
      by exact_mod_cast (mul_lt_mul_iff_left₀ two_pi_pos).1 h2⟩
  have hπ := pi_pos
  obtain ⟨i, ha, hk⟩ : ∃ i : ℤ, firstAngle v + Δ = firstAngle w + i * (2 * π) ∧
      i - -m = turnCount v w := by
    rcases hv2.lt_or_gt with hv | hv <;> rcases hw2.lt_or_gt with hw' | hw'
    · refine ⟨m, ?_, ?_⟩
      · rw [firstAngle, firstAngle, if_neg hv.le.not_gt, if_neg hw'.le.not_gt]; linarith
      · obtain ⟨a1, a2⟩ := stepAngle_mem_of_neg hv
        obtain ⟨b1, b2⟩ := stepAngle_mem_of_neg hw'
        rw [turnCount, if_pos ⟨fun hh => absurd hh hv.le.not_gt,
          fun hh => absurd hh hw'.le.not_gt⟩]
        obtain ⟨c1, c2⟩ : Δ ∈ Ioo (-π) π := by
          rcases hDet0.lt_or_gt with hh | hh
          · exact ⟨(hΔneg hh).1, by linarith [(hΔneg hh).2]⟩
          · exact ⟨by linarith [(hΔpos hh).1], (hΔpos hh).2⟩
        obtain ⟨m1, m2⟩ := hmrange (lo := -1) (hi := 1) (by push_cast; linarith)
          (by push_cast; linarith)
        omega
    · refine ⟨m + 1, ?_, ?_⟩
      · rw [firstAngle, firstAngle, if_neg hv.le.not_gt, if_pos hw']; push_cast; linarith
      · obtain ⟨a1, a2⟩ := stepAngle_mem_of_neg hv
        obtain ⟨b1, b2⟩ := stepAngle_mem_of_pos hw'
        rw [turnCount, if_neg fun hh => absurd (hh.2 hw') hv.le.not_gt]
        rcases hDet0.lt_or_gt with hh | hh
        · obtain ⟨c1, c2⟩ := hΔneg hh
          obtain ⟨m1, m2⟩ := hmrange (lo := -2) (hi := 0) (by push_cast; linarith)
            (by push_cast; linarith)
          rw [if_neg hh.le.not_gt]
          omega
        · obtain ⟨c1, c2⟩ := hΔpos hh
          obtain ⟨m1, m2⟩ := hmrange (lo := -1) (hi := 1) (by push_cast; linarith)
            (by push_cast; linarith)
          rw [if_pos hh]
          omega
    · refine ⟨m - 1, ?_, ?_⟩
      · rw [firstAngle, firstAngle, if_pos hv, if_neg hw'.le.not_gt]; push_cast; linarith
      · obtain ⟨a1, a2⟩ := stepAngle_mem_of_pos hv
        obtain ⟨b1, b2⟩ := stepAngle_mem_of_neg hw'
        rw [turnCount, if_neg fun hh => absurd (hh.1 hv) hw'.le.not_gt]
        rcases hDet0.lt_or_gt with hh | hh
        · obtain ⟨c1, c2⟩ := hΔneg hh
          obtain ⟨m1, m2⟩ := hmrange (lo := -1) (hi := 1) (by push_cast; linarith)
            (by push_cast; linarith)
          rw [if_neg hh.le.not_gt]
          omega
        · obtain ⟨c1, c2⟩ := hΔpos hh
          obtain ⟨m1, m2⟩ := hmrange (lo := 0) (hi := 2) (by push_cast; linarith)
            (by push_cast; linarith)
          rw [if_pos hh]
          omega
    · refine ⟨m, ?_, ?_⟩
      · rw [firstAngle, firstAngle, if_pos hv, if_pos hw']; linarith
      · obtain ⟨a1, a2⟩ := stepAngle_mem_of_pos hv
        obtain ⟨b1, b2⟩ := stepAngle_mem_of_pos hw'
        rw [turnCount, if_pos ⟨fun _ => hw', fun _ => hv⟩]
        obtain ⟨c1, c2⟩ : Δ ∈ Ioo (-π) π := by
          rcases hDet0.lt_or_gt with hh | hh
          · exact ⟨(hΔneg hh).1, by linarith [(hΔneg hh).2]⟩
          · exact ⟨by linarith [(hΔpos hh).1], (hΔpos hh).2⟩
        obtain ⟨m1, m2⟩ := hmrange (lo := -1) (hi := 1) (by push_cast; linarith)
          (by push_cast; linarith)
        omega
  have hL₁' : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (straightTip p w (stepAngle w)
      (legAngle (firstAngle w + i * (2 * π))
        (-stepAngle w + ((-m : ℤ) : ℝ) * (2 * π))) t)) L₁ := by
    have hb : -stepAngle v - Δ = -stepAngle w + ((-m : ℤ) : ℝ) * (2 * π) := by
      push_cast; linarith
    simp only [h1, hc, smoothTip_one, ← hΔdef] at hL₁
    simpa only [← hw, hφ, ha, hb, straightTip, tipArc, tipFrame_add_two_pi] using hL₁
  rw [mk_legAngle_shift hs hi ho hstep hN hpolw hhalf (by simp) (i := i) (j := -m) ?_ hL₁' hL', hk]
  rw [hk, turnCount]
  split_ifs <;> simp

end Canon.Skein.ShellTip
