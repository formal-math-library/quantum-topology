import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.HorizontalLoop
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.LoopRemoval
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Meridian
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.OvalShrink
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket

/-!
# The closed states with a circle round two strands

Closed by its mirror image a state of four strands is two ovals, with the bracket
`δ² = (A² + A⁻²)²`, and closed by the other state one loop, with the bracket `δ`. A horizontal circle round the strands at the abscissae `-1` and `0` slides off
the state of two pairs and becomes a third free loop. In the nested state it is linked once with
either oval, so each of these is a meridian and contributes `μ = -(A⁴ + A⁻⁴)` in place of `δ`.

## Main results

* `Canon.Skein.PlanePicture.spaceBracket_closedState`;
* `Canon.Skein.PlanePicture.spaceBracket_closedState_of_ne`;
* `Canon.Skein.PlanePicture.spaceBracket_encircled_pairs`;
* `Canon.Skein.PlanePicture.spaceBracket_encircled_nested`.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Skein.PlanePicture

open FrameParity PlaneCurves Encircling
open Closure (sn cn sn_sq_add_cn_sq)
open LineKink (framed)

/-- One oval of a state closed by its mirror image. -/
def stateOval (i b : Fin 2) : ℝ → ℂ := chainLoop fun k => closurePiece (ovalCycle i b k)

lemma isLoop_stateOval (i b : Fin 2) : IsLoop (stateOval i b) := by
  have h := isCurveSystem_ovals i
  exact ⟨h.contDiff b, h.periodic b, fun s t e => by simpa using (h.inj b b s t e).2, h.deriv_ne b⟩

lemma closedState_eq_ovals (i : Fin 2) :
    closedState i i = range (stateOval i 0) ∪ range (stateOval i 1) := by
  rw [← iUnion_range_ovals i]
  ext w
  simp [stateOval, Fin.exists_fin_two]

lemma exists_link_stateOval (i b : Fin 2) :
    ∃ L : FramedLink (𝓡 3) E3, L.support = framedPoint '' range (stateOval i b) := by
  have h := isCurveSystem_ovals i
  obtain ⟨L, -, hL⟩ := exists_link_of_curves (c := fun _ : Fin 1 => stateOval i b)
    ⟨fun _ => h.contDiff b, fun _ => h.periodic b, fun _ => h.deriv_ne b,
      fun k l s t e => ⟨Subsingleton.elim k l, (h.inj b b s t e).2⟩, fun _ => h.proper b⟩
  exact ⟨L, hL.trans (congrArg _ (iUnion_const _))⟩

lemma stateOval_bounds {i b : Fin 2} {w : ℂ} (hw : w ∈ range (stateOval i b)) :
    |w.re - capCentre i b| ≤ capWidth i b / 2 ∧ |w.im| ≤ 4 + capHeight i b ∧
      (|w.re - capCentre i b| < capWidth i b / 2 → 3 + capHeight i b < |w.im|) := by
  rw [stateOval, range_oval] at hw
  obtain ⟨u, hu, hre, him⟩ : ∃ u, |u| ≤ 4 ∧ w.re = (topPiece i b u).re ∧
      |w.im| = |(topPiece i b u).im| := by
    rcases hw with ⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · exact ⟨u, abs_le.2 hu, rfl, rfl⟩
    · exact ⟨u, abs_le.2 hu, Complex.conj_re _, by rw [Complex.conj_im, abs_neg]⟩
  have h0 : 0 ≤ (topPiece i b u).im := by
    rcases hu.eq_or_lt with e | e
    · rw [topPiece_far i b (by rw [e]; norm_num), e]; simp
    · exact (topPiece_im_pos i b e).le
  rw [hre, him, abs_of_nonneg h0, show (topPiece i b u).re = (stateCap i b u).re by simp [topPiece],
    show (topPiece i b u).im = (stateCap i b u).im + 4 by simp [topPiece]]
  have hk := capWidth_pos i b
  have hh := capHeight_nonneg i b
  rcases lt_or_ge |u| (1 / 2) with h | h
  · obtain ⟨h1, h2, h3⟩ := cap_core (c := capCentre i b) (h := capHeight i b) hk h
    change |(stateCap i b u).re - _| < _ at h1
    change _ < (stateCap i b u).im at h2
    change (stateCap i b u).im < _ at h3
    exact ⟨h1.le, by linarith, fun _ => by linarith⟩
  · obtain ⟨h1, h2⟩ := cap_side (c := capCentre i b) (k := capWidth i b) (h := capHeight i b) h
    change |(stateCap i b u).re - _| = _ at h1
    change (stateCap i b u).im = _ at h2
    rw [h1, h2, abs_of_pos hk]
    refine ⟨le_rfl, ?_, fun hlt => absurd hlt (lt_irrefl _)⟩
    have := mul_le_mul_of_nonneg_left
      (show plateau u ≤ 1 from Real.smoothTransition.le_one _) hh
    linarith

/-- In a neighbourhood of the middle height the strands are at four abscissae. -/
lemma closedState_re_of_im {i : Fin 2} {w : ℂ} (hw : w ∈ closedState i i) (h : |w.im| ≤ 5) :
    w.re = -1 ∨ w.re = 0 ∨ w.re = 1 ∨ w.re = 2 := by
  obtain ⟨b, hb⟩ : ∃ b, w ∈ range (stateOval i b) := by
    rcases (closedState_eq_ovals i).subset hw with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  obtain ⟨h1, -, h3⟩ := stateOval_bounds hb
  have he : |w.re - capCentre i b| = capWidth i b / 2 := by
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    have := h3 hlt
    have : 3 ≤ capHeight i b := by fin_cases i <;> fin_cases b <;> norm_num [capHeight]
    linarith
  rcases (abs_eq (by have := capWidth_pos i b; positivity)).1 he with e | e <;>
    fin_cases i <;> fin_cases b <;> simp [capCentre, capWidth] at e <;>
    first
    | exact .inl (by linarith) | exact .inr (.inl (by linarith))
    | exact .inr (.inr (.inl (by linarith))) | exact .inr (.inr (.inr (by linarith)))

lemma image_of_support {L : FramedLink (𝓡 3) E3} {S : Set ℂ} (h : L.support = framedPoint '' S) :
    L.image = spacePoint '' S := by
  rw [FramedLink.image, h, image_image]
  rfl

lemma spacePoint_injective : Injective spacePoint := fun v w h => by
  simpa using congrArg shadow h

/-- A horizontal loop meets the picture only on its diameter. -/
lemma levelLoop_eq_spacePoint {c ρ h σ t : ℝ} {w : ℂ} (hρ : 0 < ρ)
    (e : levelLoop c ρ h σ t = spacePoint w) :
    (w.re = c + ρ ∨ w.re = c - ρ) ∧ w.im = h := by
  have e0 := congrArg (fun p : E3 => p 0) e
  have e1 := congrArg (fun p : E3 => p 1) e
  have e2 := congrArg (fun p : E3 => p 2) e
  simp [levelLoop, spacePoint, hρ.ne'] at e0 e1 e2
  refine ⟨?_, e2.symm⟩
  have hc : cn t = 1 ∨ cn t = -1 := sq_eq_one_iff.1 (by
    have := sn_sq_add_cn_sq t
    rw [e1] at this
    linarith)
  rcases hc with hc | hc <;> rw [hc] at e0
  · left
    rw [← e0, flattened]
    ring
  · right
    rw [← e0, flattened_of_le σ (by norm_num)]
    ring

variable {R : Type*} [CommRing R] {A : Rˣ}

lemma support_empty : (FramedLink.emptyLink (𝓡 3) E3).support = ∅ := by
  simp [FramedLink.support, FramedLink.emptyLink]

lemma mk_stateOval {i b : Fin 2} {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' range (stateOval i b)) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3) := by
  refine exists_loop_removal (m := ⟨capCentre i b, 0⟩) (a := 2) (b := 12) (isLoop_stateOval i b)
    (by norm_num) (by norm_num) (fun w hw => ?_) (fun p hp => absurd hp (Set.notMem_empty p))
    support_empty (by rw [hL, empty_union])
  obtain ⟨h1, h2, -⟩ := stateOval_bounds hw
  have hk : capWidth i b / 2 ≤ 3 / 2 ∧ capHeight i b ≤ 5 := by
    fin_cases i <;> fin_cases b <;> norm_num [capWidth, capHeight]
  exact ⟨show |w.re - capCentre i b| < 2 by linarith [hk.1],
    show |w.im - 0| < 12 by rw [sub_zero]; linarith [hk.2]⟩

/-- **A state closed by its mirror image** is the square of the value of a circle. -/
theorem mk_closedState {i : Fin 2} {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState i i) :
    SkeinModule.mk (standardOrientation 3) R A L =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ 2 •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3) := by
  obtain ⟨L₀, hL₀⟩ := exists_link_stateOval i 1
  have hin : range (stateOval i 0) ⊆ rectangle ⟨capCentre i 0, 0⟩ 1 8 := fun w hw => by
    obtain ⟨h1, h2, -⟩ := stateOval_bounds hw
    have hk : capWidth i 0 = 1 ∧ capHeight i 0 = 3 := by
      fin_cases i <;> simp [capWidth, capHeight]
    rw [hk.1] at h1
    rw [hk.2] at h2
    exact ⟨show |w.re - capCentre i 0| < 1 by linarith,
      show |w.im - 0| < 8 by rw [sub_zero]; linarith⟩
  have hQ : ∀ p ∈ framedPoint '' range (stateOval i 1),
      shadow p.proj ∉ rectangle ⟨capCentre i 0, 0⟩ 1 8 := by
    rintro _ ⟨w, hw, rfl⟩ ⟨h4, h5⟩
    rw [proj_framedPoint, shadow_spacePoint] at h4 h5
    obtain ⟨h1, -, h3⟩ := stateOval_bounds hw
    simp only [sub_zero] at h5
    fin_cases i <;> simp [capCentre, capWidth, capHeight] at h1 h3 h4
    · linarith [(abs_le.1 h1).1, (abs_lt.1 h4).2]
    · linarith [h3 (by linarith)]
  rw [exists_loop_removal (isLoop_stateOval i 0) one_pos (by norm_num) hin hQ hL₀
    (by rw [hL, closedState_eq_ovals, image_union, union_comm]), mk_stateOval hL₀, smul_smul,
    ← pow_two]

/-- The closure of a state by the other one is one loop. -/
lemma exists_isLoop_closedState {i j : Fin 2} (hij : i ≠ j) :
    ∃ c : ℝ → ℂ, IsLoop c ∧ range c = closedState i j := by
  have h := isCurveSystem_mixed
  have hc : IsLoop (chainLoop fun k => closurePiece (mixedCycle k)) :=
    ⟨h.contDiff 0, h.periodic 0, fun s t e => by simpa using (h.inj 0 0 s t e).2, h.deriv_ne 0⟩
  have hr : range (chainLoop fun k => closurePiece (mixedCycle k)) = closedState 0 1 := by
    rw [← iUnion_range_mixed, iUnion_const]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · exact ⟨_, hc, hr⟩
  · refine ⟨fun t => conj (chainLoop (fun k => closurePiece (mixedCycle k)) t),
      ⟨Complex.conjCLE.contDiff.comp hc.contDiff, fun t => congrArg conj (hc.periodic t),
        fun s t e => hc.inj s t ((starRingEnd ℂ).injective e), fun t => ?_⟩, ?_⟩
    · have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
        (hc.contDiff.differentiable (by simp) t).hasDerivAt).deriv
      exact h ▸ fun e => hc.deriv_ne t (by simpa using e)
    · show _ = closedState 1 0
      rw [← image_conj_closedState, ← hr]
      exact range_comp conj _

/-- **A state closed by the other one** has the value of a circle. -/
theorem mk_closedState_of_ne {i j : Fin 2} (hij : i ≠ j) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState i j) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3) := by
  obtain ⟨c, hc, hr⟩ := exists_isLoop_closedState hij
  refine exists_loop_removal (m := ⟨1 / 2, 0⟩) (a := 3) (b := 12) hc (by norm_num) (by norm_num)
    (fun w hw => ?_) (fun p hp => absurd hp (Set.notMem_empty p)) support_empty
    (by rw [hL, hr, empty_union])
  obtain ⟨k, b, hb⟩ : ∃ k b, w ∈ range (stateOval k b) := by
    have hw' : w ∈ closedState i i ∪ closedState j j := by
      rcases hr.subset hw with h | h
      exacts [.inl (.inl h), .inr (.inr h)]
    simp only [closedState_eq_ovals, mem_union] at hw'
    rcases hw' with (h | h) | (h | h) <;> exact ⟨_, _, h⟩
  obtain ⟨h1, h2, -⟩ := stateOval_bounds hb
  have hk : |capCentre k b - 1 / 2| + capWidth k b / 2 < 3 ∧ capHeight k b ≤ 5 := by
    fin_cases k <;> fin_cases b <;> norm_num [capCentre, capWidth, capHeight, abs_of_pos]
  exact ⟨show |w.re - 1 / 2| < 3 by
      linarith [abs_sub_le w.re (capCentre k b) (1 / 2), hk.1],
    show |w.im - 0| < 12 by rw [sub_zero]; linarith [hk.2]⟩

/-- The horizontal circle round the strands at `-1` and `0` at the height `h`. -/
def encircling (h : ℝ) : Set (TangentBundle (𝓡 3) E3) :=
  loopPoints (levelLoop (-(1 / 2)) (9 / 10) h 0) (levelFrame 0)

/-- **The circle slides off the state of two pairs.** -/
theorem mk_encircled_pairs {h : ℝ} {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState 0 0 ∪ encircling h) :
    SkeinModule.mk (standardOrientation 3) R A L =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ 3 •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3) := by
  obtain ⟨L₀, -, hL₀⟩ := exists_link_closedState 0 0
  have hbounds : ∀ w ∈ closedState 0 0,
      w.re ≠ -(1 / 2) + 9 / 10 ∧ w.re ≠ -(1 / 2) - 9 / 10 ∧ |w.im| ≤ 7 := fun w hw => by
    rcases (closedState_eq_ovals 0).subset hw with h | h <;>
      obtain ⟨h1, h2, -⟩ := stateOval_bounds h <;>
      simp [capCentre, capWidth, capHeight] at h1 h2 <;>
      obtain ⟨h1, h1'⟩ := abs_le.1 h1 <;>
      exact ⟨fun e => by linarith, fun e => by linarith, by linarith⟩
  -- upwards
  obtain ⟨L₁, hL₁, e₁⟩ := exists_mk_eq_moving_loop
    (x := fun s => levelLoop (-(1 / 2)) (9 / 10) ((1 - s) * h + 8 * s) 0)
    (v := fun _ => levelFrame 0)
    (contDiff_levelLoop contDiff_const contDiff_const
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_const.mul contDiff_fst))
      contDiff_const contDiff_snd)
    (contDiff_levelFrame contDiff_const contDiff_snd)
    (fun s _ => isFramedLoop_level _ _ (by norm_num) ⟨le_rfl, zero_le_one⟩)
    (L₀ := L₀) (fun s _ t hmem => by
      rw [image_of_support hL₀] at hmem
      obtain ⟨w, hw, e⟩ := hmem
      obtain ⟨h1, h2, -⟩ := hbounds w hw
      rcases (levelLoop_eq_spacePoint (by norm_num) e.symm).1 with e' | e'
      exacts [h1 e', h2 e'])
    (L := L) (by rw [hL, hL₀]; simp [encircling]) A
  -- into the picture
  obtain ⟨L₂, hL₂, e₂⟩ := exists_mk_eq_moving_loop
    (x := fun s => turnedLoop (-(1 / 2)) (9 / 10) 8 (s * (Real.pi / 2)))
    (v := fun s _ => turnedFrame (s * (Real.pi / 2)))
    (contDiff_turnedLoop contDiff_const contDiff_const contDiff_const
      (contDiff_fst.mul contDiff_const) contDiff_snd)
    (contDiff_turnedFrame (contDiff_fst.mul contDiff_const))
    (fun s _ => isFramedLoop_turned _ _ _ (by norm_num))
    (L₀ := L₀) (fun s _ t hmem => by
      rw [image_of_support hL₀] at hmem
      obtain ⟨w, hw, e⟩ := hmem
      have e2 := congrArg (fun p : E3 => p 2) e
      simp [spacePoint, turnedLoop] at e2
      have hb := (abs_le.1 (hbounds w hw).2.2).2
      have := Real.abs_sin_le_one (2 * Real.pi * t)
      have h3 : |sn t * Real.sin (s * (Real.pi / 2))| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
      nlinarith [(abs_le.1 h3).2])
    (L := L₁) (by
      rw [hL₁, zero_mul, (turnedLoop_zero (-(1 / 2)) (9 / 10) 8).1,
        (turnedLoop_zero (-(1 / 2)) (9 / 10) 8).2]
      simp) A
  -- a free loop
  let c : ℝ → ℂ := fun t => ⟨-(1 / 2) + 9 / 10 * cn t, 8 - 9 / 10 * sn t⟩
  have hloop := isFramedLoop_turned (-(1 / 2)) 8 (Real.pi / 2) (show (0 : ℝ) < 9 / 10 by norm_num)
  have hcd : ContDiff ℝ ∞ c :=
    contDiff_mk (contDiff_const.add (contDiff_const.mul Closure.contDiff_cn))
      (contDiff_const.sub (contDiff_const.mul Closure.contDiff_sn))
  have hc : IsLoop c :=
    { contDiff := hcd
      periodic := fun t => by simp [c, Closure.sn_add_one, Closure.cn_add_one]
      inj := fun s t e => hloop.inj s t (by
        rw [(turnedLoop_pi_div_two _ _ _ s).1, (turnedLoop_pi_div_two _ _ _ t).1]
        exact congrArg spacePoint e)
      deriv_ne := fun t ht => by
        have h1 := (hasDerivAt_spacePoint ((hcd.differentiable (by simp) t).hasDerivAt)).deriv
        rw [show (fun u => spacePoint (c u)) = turnedLoop (-(1 / 2)) (9 / 10) 8 (Real.pi / 2) from
          funext fun u => ((turnedLoop_pi_div_two _ _ _ u).1).symm, ht] at h1
        have h0 : deriv (turnedLoop (-(1 / 2)) (9 / 10) 8 (Real.pi / 2)) t = 0 := by
          rw [h1]; ext k; fin_cases k <;> simp [spacePoint]
        exact (hloop.independent t).ne_zero 0 h0 }
  have hin : range c ⊆ rectangle ⟨-(1 / 2), 8⟩ 1 (19 / 20) := by
    rintro _ ⟨t, rfl⟩
    have h1 := Real.abs_cos_le_one (2 * Real.pi * t)
    have h2 := Real.abs_sin_le_one (2 * Real.pi * t)
    refine ⟨show |-(1 / 2) + 9 / 10 * cn t - -(1 / 2)| < 1 from ?_,
      show |8 - 9 / 10 * sn t - 8| < 19 / 20 from ?_⟩
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      unfold cn; linarith
    · rw [show 8 - 9 / 10 * sn t - 8 = -(9 / 10 * sn t) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      unfold sn; linarith
  have hQ : ∀ p ∈ framedPoint '' closedState 0 0,
      shadow p.proj ∉ rectangle ⟨-(1 / 2), 8⟩ 1 (19 / 20) := by
    rintro _ ⟨w, hw, rfl⟩ ⟨-, h5⟩
    rw [proj_framedPoint, shadow_spacePoint] at h5
    change |w.im - 8| < 19 / 20 at h5
    linarith [(abs_le.1 (hbounds w hw).2.2).2, (abs_lt.1 h5).1]
  rw [e₁, e₂, exists_loop_removal hc one_pos (by norm_num) hin hQ hL₀ ?_, mk_closedState hL₀,
    smul_smul, ← pow_succ']
  rw [hL₂, hL₀, loopPoints, ← range_comp framedPoint c, one_mul]
  refine congrArg (_ ∪ ·) (congrArg range (funext fun t => ?_))
  rw [(turnedLoop_pi_div_two _ _ _ t).1, (turnedLoop_pi_div_two (-(1 / 2)) (9 / 10) 8 t).2]
  rfl

/-- The box about the right end of the flattened circle. -/
def slimBox : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, p 1 / 2, p 2]
      invFun := fun p => !₂[p 0, 2 * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_div_assoc]
      left_inv := fun p => by ext i; fin_cases i <;> simp; ring
      right_inv := fun p => by ext i; fin_cases i <;> simp }

/-- The box about a strand of the picture. -/
def uprightBox : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[-p 0, p 2, p 1]
      invFun := fun p => !₂[-p 0, p 2, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

lemma isPositiveEmbedding_slimBox (b : E3) :
    IsPositiveEmbedding (standardOrientation 3) (affineChart b slimBox) :=
  isPositiveEmbedding_affineChart b _ (by rw [Matrix.det_fin_three]; simp [slimBox])

lemma isPositiveEmbedding_uprightBox (b : E3) :
    IsPositiveEmbedding (standardOrientation 3) (affineChart b uprightBox) :=
  isPositiveEmbedding_affineChart b _ (by rw [Matrix.det_fin_three]; simp [uprightBox])

lemma innerOval_eq : innerOval = range (stateOval 1 0) := by
  have hY := isOvalHeight_innerHeight (s := 0) ⟨le_rfl, zero_le_one⟩
  have h0 : ∀ u, ovalCentre + halfOval (innerHeight 0) 0 u = topPiece 1 0 u := fun u => by
    rw [show halfOval (innerHeight 0) 0 u = ⟨shoulder u, innerHeight 0 u⟩ from rfl]
    apply Complex.ext <;>
      simp [ovalCentre, innerHeight, topPiece, stateCap, cap, capCentre, capWidth, capHeight]
    ring
  have h1 : ∀ u, ovalCentre + halfOval (innerHeight 0) 1 u = conj (topPiece 1 0 (-u)) := fun u => by
    rw [show halfOval (innerHeight 0) 1 u = ⟨shoulder (-u), -innerHeight 0 (-u)⟩ from rfl]
    apply Complex.ext <;>
      simp [ovalCentre, innerHeight, topPiece, stateCap, cap, capCentre, capWidth, capHeight]
    ring
  rw [stateOval, range_oval, innerOval, show (fun t => ovalCentre + ovalLoop (innerHeight 0) t) =
    (ovalCentre + ·) ∘ chainLoop (halfOval (innerHeight 0)) from rfl, range_comp,
    range_chainLoop_closure hY.isChain, image_iUnion]
  refine Subset.antisymm (iUnion_subset fun k => ?_) (union_subset
    (subset_iUnion_of_subset (0 : ZMod 2) ?_) (subset_iUnion_of_subset (1 : ZMod 2) ?_))
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    fin_cases k
    · exact .inl ⟨u, hu, (h0 u).symm⟩
    · exact .inr ⟨_, ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, (h1 u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, h0 u⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨_, ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, ?_⟩
    show ovalCentre + halfOval (innerHeight 0) 1 (-u) = _
    rw [h1, neg_neg]

lemma roundPoints_eq :
    roundPoints = framed (𝓡 3) (affineChart (spacePoint ovalCentre) slimBox) ''
      meridianSet (3 / 4) := by
  have key : ∀ t θ, cn t = Real.cos θ → sn t = -Real.sin θ →
      (⟨spacePoint (ovalCentre + (3 / 4 : ℝ) • roundPoint t), spacePoint (roundPoint t)⟩ :
          TangentBundle (𝓡 3) E3) =
        framed (𝓡 3) (affineChart (spacePoint ovalCentre) slimBox)
          (circlePt (3 / 4) θ, circlePt 1 θ) := fun t θ hc hs => by
    rw [framed_affineChart]
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · ext i
      fin_cases i <;> simp [slimBox, circlePt, spacePoint, roundPoint, hc, hs]
    · show spacePoint (roundPoint t) = slimBox (circlePt 1 θ)
      ext i
      fin_cases i <;> simp [slimBox, circlePt, spacePoint, roundPoint, hc, hs]
  rw [roundPoints, loopPoints, meridianSet, ← range_comp]
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨t, rfl⟩ := hz
    exact ⟨-(2 * Real.pi * t), (key t _ (by simp [cn]) (by simp [sn])).symm⟩
  · obtain ⟨θ, rfl⟩ := hz
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact ⟨-θ / (2 * Real.pi), key _ θ (by simp [cn, mul_div_cancel₀ _ hp])
      (by simp [sn, mul_div_cancel₀ _ hp])⟩

lemma level_eq_upright :
    loopPoints (levelLoop (-1) (3 / 4) 0 0) (levelFrame 1) =
      framed (𝓡 3) (affineChart (spacePoint (-1)) uprightBox) '' meridianSet (3 / 4) := by
  have key : ∀ t θ, cn t = -Real.cos θ → sn t = -Real.sin θ →
      (⟨levelLoop (-1) (3 / 4) 0 0 t, levelFrame 1 t⟩ : TangentBundle (𝓡 3) E3) =
        framed (𝓡 3) (affineChart (spacePoint (-1)) uprightBox)
          (circlePt (3 / 4) θ, circlePt 1 θ) := fun t θ hc hs => by
    rw [framed_affineChart]
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · ext i
      fin_cases i <;> simp [uprightBox, circlePt, spacePoint, levelLoop, hc, hs]
    · show levelFrame 1 t = uprightBox (circlePt 1 θ)
      ext i
      fin_cases i <;> simp [uprightBox, circlePt, levelFrame, hc, hs]
  rw [loopPoints, meridianSet, ← range_comp]
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨t, rfl⟩ := hz
    exact ⟨2 * Real.pi * t + Real.pi, (key t _ (by simp [cn]) (by simp [sn])).symm⟩
  · obtain ⟨θ, rfl⟩ := hz
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact ⟨(θ - Real.pi) / (2 * Real.pi),
      key _ θ (by simp [cn, mul_div_cancel₀ _ hp]) (by simp [sn, mul_div_cancel₀ _ hp])⟩

/-- The outer oval is the only thing in the box about its left side. -/
lemma line_outer {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' range (stateOval 1 1)) :
    {z ∈ L.support | z.proj ∈ affineChart (spacePoint (-1)) uprightBox '' modelBox} =
      framed (𝓡 3) (affineChart (spacePoint (-1)) uprightBox) '' inBox (lineSet {0}) := by
  ext z
  constructor
  · rintro ⟨hz, q, hq, e⟩
    obtain ⟨w, hw, rfl⟩ := hL.subset hz
    obtain ⟨h1, -, h3⟩ := stateOval_bounds hw
    have e0 := congrArg (fun p : E3 => p 0) e
    have e1 := congrArg (fun p : E3 => p 1) e
    have e2 := congrArg (fun p : E3 => p 2) e
    simp [affineChart, uprightBox, spacePoint] at e0 e1 e2
    simp [capCentre, capWidth, capHeight] at h1 h3
    have hq0 := abs_lt.1 (hq 0)
    have hq1 : |w.im| < 1 := e2 ▸ hq 1
    have hre : w.re = -1 := by
      rcases lt_or_ge |w.re - 1 / 2| (3 / 2) with h | h
      · linarith [h3 (by simpa using h)]
      · rcases le_abs.1 h with h | h <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    refine ⟨(q, vertical), ⟨⟨?_, e1, rfl⟩, hq⟩, ?_⟩
    · simp
      linarith
    · rw [framed_affineChart]
      refine TotalSpace.ext e (heq_of_eq ?_)
      show uprightBox vertical = normal
      ext i
      fin_cases i <;> simp [uprightBox, vertical, normal]
  · rintro ⟨⟨p, v⟩, ⟨⟨h0, h2, hv⟩, hb⟩, rfl⟩
    simp only [Finset.mem_singleton] at h0
    simp only at h2 hv
    subst hv
    refine ⟨?_, p, hb, rfl⟩
    rw [hL, framed_affineChart]
    have hp1 : |p 1| < 1 := hb 1
    have hu : |(-(4 - |p 1|))| = 4 - |p 1| := by rw [abs_neg, abs_of_pos (by linarith)]
    have hfar : topPiece 1 1 (-(4 - |p 1|)) = ⟨-1, |p 1|⟩ := by
      rw [topPiece_far _ _ (by rw [hu]; linarith), if_neg (by linarith), hu]
      apply Complex.ext <;> simp [capCentre, capWidth]
      norm_num
    refine ⟨⟨-1, p 1⟩, ?_, ?_⟩
    · rw [stateOval, range_oval]
      have hu4 : -(4 - |p 1|) ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [abs_nonneg (p 1)], by linarith⟩
      rcases le_total 0 (p 1) with hp | hp
      · exact .inl ⟨_, hu4, by rw [hfar, abs_of_nonneg hp]⟩
      · refine .inr ⟨_, ⟨_, hu4, rfl⟩, ?_⟩
        rw [hfar, abs_of_nonpos hp]
        apply Complex.ext <;> simp
    · refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · ext i
        fin_cases i <;> simp [uprightBox, spacePoint, h0, h2]
      · show normal = uprightBox vertical
        ext i
        fin_cases i <;> simp [uprightBox, vertical, normal]

/-- The straight side of the flattened circle is the only thing in the box about its middle. -/
lemma line_flattened {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' range (stateOval 1 1) ∪
      loopPoints (levelLoop (-(1 / 2)) 1 0 1) (levelFrame 0)) :
    {z ∈ L.support | z.proj ∈ affineChart (spacePoint ovalCentre) slimBox '' modelBox} =
      framed (𝓡 3) (affineChart (spacePoint ovalCentre) slimBox) '' inBox (lineSet {0}) := by
  ext z
  constructor
  · rintro ⟨hz, q, hq, e⟩
    have hq0 := abs_lt.1 (hq 0)
    have hq1 := abs_lt.1 (hq 1)
    have hq2 : |q 2| < 1 := hq 2
    rcases hL.subset hz with ⟨w, hw, rfl⟩ | ⟨t, rfl⟩
    · exfalso
      obtain ⟨-, -, h3⟩ := stateOval_bounds hw
      have e0 := congrArg (fun p : E3 => p 0) e
      have e2 := congrArg (fun p : E3 => p 2) e
      simp [affineChart, slimBox, spacePoint, ovalCentre] at e0 e2
      simp [capCentre, capWidth, capHeight] at h3
      rw [← e0, ← e2] at h3
      linarith [h3 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    · have e0 := congrArg (fun p : E3 => p 0) e
      have e1 := congrArg (fun p : E3 => p 1) e
      have e2 := congrArg (fun p : E3 => p 2) e
      simp [affineChart, slimBox, spacePoint, ovalCentre, levelLoop] at e0 e1 e2
      have hsq := sn_sq_add_cn_sq t
      have hc : 3 / 4 ≤ cn t := by
        rcases le_or_gt (cn t) 0 with hc | hc
        · rw [flattened_of_le 1 (by linarith)] at e0
          linarith
        · rw [← e1] at hsq
          nlinarith
      rw [flattened_one_of_le hc] at e0
      refine ⟨(q, vertical), ⟨⟨by simp; linarith, e2, rfl⟩, hq⟩, ?_⟩
      rw [framed_affineChart]
      refine TotalSpace.ext e (heq_of_eq ?_)
      show slimBox vertical = levelFrame 0 t
      ext i
      fin_cases i <;> simp [slimBox, vertical, levelFrame]
  · rintro ⟨⟨p, v⟩, ⟨⟨h0, h2, hv⟩, hb⟩, rfl⟩
    simp only [Finset.mem_singleton] at h0
    simp only at h2 hv
    subst hv
    refine ⟨hL.superset (.inr ?_), p, hb, rfl⟩
    have hp1 := abs_lt.1 (hb 1 : |p 1| < 1)
    have hpos : 0 ≤ 1 - (p 1 / 2) ^ 2 := by nlinarith
    obtain ⟨t, hs, hc⟩ := Closure.exists_sn_cn (S := p 1 / 2) (C := √(1 - (p 1 / 2) ^ 2))
      (by rw [Real.sq_sqrt hpos]; ring)
    have hc' : 3 / 4 ≤ cn t := by
      rw [hc]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    refine ⟨t, ?_⟩
    rw [framed_affineChart]
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · ext i
      fin_cases i <;> simp [slimBox, spacePoint, ovalCentre, levelLoop, h0, h2, hs,
        flattened_one_of_le hc']
      norm_num
    · show levelFrame 0 t = slimBox vertical
      ext i
      fin_cases i <;> simp [slimBox, vertical, levelFrame]

/-- **In the nested state the ovals are meridians of the circle.** -/
theorem mk_encircled_nested {h : ℝ} (hh : |h| ≤ 1) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState 1 1 ∪ encircling h) :
    SkeinModule.mk (standardOrientation 3) R A L =
      ((-((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4)) ^ 2 * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3) := by
  obtain ⟨L₀, -, hL₀⟩ := exists_link_closedState 1 1
  obtain ⟨Lo, hLo⟩ := exists_link_stateOval 1 1
  -- flattened, at height zero
  obtain ⟨L₁, hL₁, e₁⟩ := exists_mk_eq_moving_loop
    (x := fun s => levelLoop (-(1 / 2)) (9 / 10 + s / 10) ((1 - s) * h) s)
    (v := fun _ => levelFrame 0)
    (contDiff_levelLoop contDiff_const (contDiff_const.add (contDiff_fst.div_const _))
      ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst contDiff_snd)
    (contDiff_levelFrame contDiff_const contDiff_snd)
    (fun s hs => isFramedLoop_level _ _ (by linarith [hs.1]) hs)
    (L₀ := L₀) (fun s hs t hmem => by
      rw [image_of_support hL₀] at hmem
      obtain ⟨w, hw, e⟩ := hmem
      obtain ⟨h1, h2⟩ := levelLoop_eq_spacePoint (by linarith [hs.1]) e.symm
      have h3 : |w.im| ≤ 1 := by
        rw [h2, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
        exact mul_le_one₀ (by linarith [hs.1]) (abs_nonneg _) hh
      rcases closedState_re_of_im hw (by linarith) with e' | e' | e' | e' <;>
        rcases h1 with h1 | h1 <;> linarith [hs.1, hs.2])
    (L := L) (by rw [hL, hL₀]; simp [encircling]) A
  -- the inner oval round the straight side
  obtain ⟨Lb, hLb⟩ := exists_link_beside
    (isFramedLoop_level (-(1 / 2)) 0 (l := 0) one_pos (σ := 1) ⟨zero_le_one, le_rfl⟩) Lo
    (fun t hmem => by
      rw [image_of_support hLo] at hmem
      obtain ⟨w, hw, e⟩ := hmem
      obtain ⟨h1, h2⟩ := levelLoop_eq_spacePoint one_pos e.symm
      rcases closedState_re_of_im ((closedState_eq_ovals 1).superset (.inr hw))
        (by rw [h2]; norm_num) with e' | e' | e' | e' <;>
        rcases h1 with h1 | h1 <;> linarith)
  obtain ⟨L₂, hL₂, e₂⟩ := exists_mk_eq_inner_oval_round A (L₀ := Lb) (L := L₁)
    (fun w hre him hne hmem => by
      rw [FramedLink.image, hLb, image_union] at hmem
      rcases hmem with hmem | ⟨_, ⟨t, rfl⟩, e⟩
      · rw [hLo, image_image] at hmem
        obtain ⟨v, hv, e⟩ := hmem
        obtain rfl : v = w := spacePoint_injective e
        obtain ⟨-, -, h3⟩ := stateOval_bounds hv
        simp [ovalCentre] at hre him
        simp [capCentre, capWidth, capHeight] at h3
        linarith [h3 (lt_of_le_of_lt hre (by norm_num))]
      · obtain ⟨h1, h2⟩ := levelLoop_eq_spacePoint one_pos e
        simp [ovalCentre] at hre
        rcases h1 with h1 | h1
        · exact hne (Complex.ext (by simp [ovalCentre, h1]; norm_num) (by simp [ovalCentre, h2]))
        · rw [h1] at hre; norm_num [abs_le] at hre)
    (by
      rw [hL₁, hL₀, hLb, hLo, innerOval_eq, closedState_eq_ovals, image_union]
      simp only [show (9 / 10 + 1 / 10 : ℝ) = 1 by norm_num, sub_self, zero_mul]
      ac_rfl)
  rw [hLb, roundPoints_eq, ← hLb] at hL₂
  -- the circle round the outer oval
  obtain ⟨L₃, hL₃, e₃⟩ := exists_mk_eq_moving_loop
    (x := fun s => levelLoop (-(1 / 2) - s / 2) (1 - s / 4) 0 (1 - s))
    (v := fun s => levelFrame s)
    (contDiff_levelLoop (contDiff_const.sub (contDiff_fst.div_const _))
      (contDiff_const.sub (contDiff_fst.div_const _)) contDiff_const
      (contDiff_const.sub contDiff_fst) contDiff_snd)
    (contDiff_levelFrame contDiff_fst contDiff_snd)
    (fun s hs => isFramedLoop_level _ _
        (by linarith [hs.2]) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (L₀ := Lo) (fun s hs t hmem => by
      rw [image_of_support hLo] at hmem
      obtain ⟨w, hw, e⟩ := hmem
      obtain ⟨h1, h2⟩ := levelLoop_eq_spacePoint (by linarith [hs.2]) e.symm
      obtain ⟨h3, -, h4⟩ := stateOval_bounds hw
      simp [capCentre, capWidth, capHeight] at h3 h4
      rw [h2] at h4
      obtain ⟨h3, h3'⟩ := abs_le.1 h3
      rcases h1 with h1 | h1
      · have := h4 (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        norm_num at this
      · linarith [hs.1])
    (L := Lb) (by rw [hLb]; simp) A
  simp only [show (-(1 / 2) - 1 / 2 : ℝ) = -1 by norm_num, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
    sub_self, level_eq_upright] at hL₃
  rw [e₁, e₂, mk_meridian A (isPositiveEmbedding_slimBox _)
      (line_flattened (hLb.trans (by rw [hLo])))
      hL₂, e₃, mk_meridian A (isPositiveEmbedding_uprightBox _) (line_outer hLo) hL₃,
    mk_stateOval hLo, smul_smul, smul_smul, ← pow_two]

/-- The bracket of a state closed by its mirror image. -/
theorem spaceBracket_closedState {i : Fin 2} {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState i i) :
    SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ 2 := by
  rw [mk_closedState hL, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one]

/-- The bracket of a state closed by the other one. -/
theorem spaceBracket_closedState_of_ne {i j : Fin 2} (hij : i ≠ j) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState i j) :
    SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) := by
  rw [mk_closedState_of_ne hij hL, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one]

/-- The bracket of the state of two pairs with the circle. -/
theorem spaceBracket_encircled_pairs {h : ℝ} {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState 0 0 ∪ encircling h) :
    SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ 3 := by
  rw [mk_encircled_pairs hL, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one]

/-- The bracket of the nested state with the circle. -/
theorem spaceBracket_encircled_nested {h : ℝ} (hh : |h| ≤ 1) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = framedPoint '' closedState 1 1 ∪ encircling h) :
    SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) =
      (-((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4)) ^ 2 * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) := by
  rw [mk_encircled_nested hh hL, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one]

end Canon.Skein.PlanePicture

end
