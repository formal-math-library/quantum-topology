/-
The two orders of the ends of the loop around the puncture of the punctured disc.
-/
import Canon.Lemmas.Skein.MullerExchange.ReturnArc
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.VerticalArcOrder
import Canon.Skein.Muller.Witnesses.PuncturedLoopChart

/-!
# Muller's boundary skein relation for the loop around the puncture

On the punctured disc with one marked point the loop around the puncture is a tangle in two ways:
its start, which is the end clockwise to the other, is the higher or the lower end.  Slide the
higher end over the lower one, in the chart `Skein.PuncturedLoop.chart`: the loop gets one
crossing near the marked point.  One smoothing of the crossing has a trivial arc, the other is
the loop with the other order of its ends.  So the class of the rising loop is `q⁻¹` times that
of the falling one, and at `q = v ^ 2` the two products `v • rising` and `v⁻¹ • falling`, Muller's
class of the loop with simultaneous ends, agree.

## Main definitions and statements

* `Skein.PuncturedLoop.slideCurve u`: the loop with its ends slid past each other by `u`.
* `Skein.PuncturedLoop.mk_loopTangle_of_lt_eq`: the class of a rising loop is `q⁻¹` times the
  class of a falling one.
* `Skein.PuncturedLoop.smul_mk_loopTangle_eq`: the boundary skein relation.
-/

open scoped Manifold ContDiff Topology
open Manifold Set Real

noncomputable section

namespace Skein

namespace PuncturedLoop

open Surface Surface.FoldedDisc HalfPlaneBand MullerExchange
open Skein.MarkedDisc (clamp clamp_mem clamp_of_mem)

/-! ### The slide -/

/-- The bend of an end of the loop at the parameter distance `t` from it: it is `-2` at the
marked point and `0` from `t = 3 / 32` on. -/
def bend (t : ℝ) : ℝ :=
  crossUpperY (16 * t) - 1

/-- The change of the angle along the slide: it is opposite at the two ends of the loop. -/
def slideTurn (t : ℝ) : ℝ :=
  2 * π * t * bend t - 2 * π * (1 - t) * bend (1 - t)

/-- The loop with its ends slid past each other by `u`: for `u = 1` they cross once. -/
def slideCurve (u t : ℝ) : punctured :=
  polarPoint t (MarkedLoop.phase (clamp t) + u * slideTurn (clamp t))

/-- Without a slide the curve is the loop. -/
theorem slideCurve_zero : slideCurve 0 = loop := by
  funext t
  rw [slideCurve, loop_eq_polarPoint, zero_mul, add_zero]

/-- The bend vanishes from `3 / 32` on. -/
theorem bend_eq_zero {t : ℝ} (h : 3 / 32 ≤ t) : bend t = 0 := by
  rw [bend, crossUpperY, twistCoord_self_of_le (by linarith), sub_self]

/-- The bend lies between `-2` and `0`. -/
theorem bend_mem (t : ℝ) : bend t ∈ Icc (-2 : ℝ) 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_crossUpperY_le_one (16 * t))
  exact ⟨by rw [bend]; linarith, by rw [bend]; linarith⟩

/-- The turn is smooth. -/
theorem contDiff_slideTurn : ContDiff ℝ ∞ slideTurn := by
  have h : ContDiff ℝ ∞ bend :=
    (contDiff_crossUpperY.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  exact ((contDiff_const.mul contDiff_id).mul h).sub
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
      (h.comp (contDiff_const.sub contDiff_id)))

/-- The turn at the first half of the loop. -/
theorem slideTurn_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : slideTurn t = 2 * π * t * bend t := by
  rw [slideTurn, bend_eq_zero (t := 1 - t) (by linarith), mul_zero, sub_zero]

/-- The turn at the second end is opposite to that at the first. -/
theorem slideTurn_one_sub (t : ℝ) : slideTurn (1 - t) = -slideTurn t := by
  rw [slideTurn, slideTurn, sub_sub_cancel, neg_sub]

/-- The point of the plane under a point of the slid loop. -/
theorem slideCurve_val (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (slideCurve u t : ClosedBall 2).val =
      polarCurve t (MarkedLoop.phase t + u * slideTurn t) := by
  rw [slideCurve, polarPoint_val ht, clamp_of_mem ht]

/-- The slide is smooth in the amount and the parameter. -/
theorem contMDiffOn_slideCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {U T : E → ℝ} (hU : ContDiff ℝ ∞ U) (hT : ContDiff ℝ ∞ T) (hs : MapsTo T s (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun x => slideCurve (U x) (T x)) s := by
  intro x hx
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine ClosedBall.contMDiffOn_of_val ?_ x hx
  have hθ : ContDiff ℝ ∞ fun x => MarkedLoop.phase (T x) + U x * slideTurn (T x) :=
    (contDiff_const.mul ((contDiff_const.mul hT).sub contDiff_const)).add
      (hU.mul (contDiff_slideTurn.comp hT))
  have hv : ContDiff ℝ ∞ fun x =>
      polarCurve (T x) (MarkedLoop.phase (T x) + U x * slideTurn (T x)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_rad.comp hT).mul hθ.cos
    · exact (contDiff_rad.comp hT).mul hθ.sin
  exact hv.contMDiff.contMDiffOn.congr fun y hy => slideCurve_val _ (hs hy)

/-- The slid loop has nowhere the velocity zero. -/
theorem mfderivWithin_slideCurve_ne_zero (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (slideCurve u) (Icc 0 1) t ≠ 0 := by
  intro h0
  set F : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s => polarCurve s (MarkedLoop.phase s + u * slideTurn s) with hF
  have hd : HasDerivAt slideTurn (deriv slideTurn t) t :=
    ((contDiff_slideTurn.differentiable (by simp)) t).hasDerivAt
  set θ' := 2 * π + u * deriv slideTurn t
  have hθ : HasDerivAt (fun s => MarkedLoop.phase s + u * slideTurn s) θ' t :=
    (MarkedLoop.hasDerivAt_phase t).add (hd.const_mul u)
  have hX := (MarkedLoop.hasDerivAt_rad t).mul hθ.cos
  have hY := (MarkedLoop.hasDerivAt_rad t).mul hθ.sin
  have hFd : DifferentiableAt ℝ F t := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact hX.differentiableAt
    · exact hY.differentiableAt
  have hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : punctured => (y : ClosedBall 2).val) (slideCurve u t) :=
    ((ClosedBall.contMDiff_val ((slideCurve u t : punctured) : ClosedBall 2)).mdifferentiableAt
      (by simp)).comp _
        ((contMDiff_subtype_val (n := 1) (slideCurve u t)).mdifferentiableAt one_ne_zero)
  have hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (slideCurve u) (Icc 0 1) t :=
    (contMDiffOn_slideCurve (U := fun _ : ℝ => u) (T := id) contDiff_const contDiff_id
      (fun _ h => h) t ht).mdifferentiableWithinAt (by simp)
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have hchain := mfderiv_comp_mfderivWithin t hg hc (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud)
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : punctured => (y : ClosedBall 2).val) ∘ slideCurve u) (Icc 0 1) t =
      fderiv ℝ F t := by
    rw [mfderivWithin_eq_fderivWithin, ← hFd.fderivWithin hud]
    exact fderivWithin_congr (fun s hs => slideCurve_val u hs) (slideCurve_val u ht)
  rw [h0, ContinuousLinearMap.comp_zero, h1] at hchain
  have hzero : ∀ i : Fin 2, HasDerivAt (fun s => F s i) 0 t := by
    intro i
    have h := (DiscTriangle.hasFDerivAt_coord (F t) i).comp_hasDerivAt t hFd.hasDerivAt
    rw [show deriv F t = 0 from DFunLike.congr_fun hchain (1 : ℝ), map_zero] at h
    exact h
  have e0 := hX.unique (hzero 0)
  have e1 := hY.unique (hzero 1)
  set θ := MarkedLoop.phase t + u * slideTurn t
  have key : (t - 1 / 2) ^ 2 + (MarkedLoop.rad t * θ') ^ 2 = 0 := by
    linear_combination
      ((t - 1 / 2) * cos θ + MarkedLoop.rad t * (-sin θ * θ')) * e0 +
      ((t - 1 / 2) * sin θ + MarkedLoop.rad t * (cos θ * θ')) * e1 -
      ((t - 1 / 2) ^ 2 + (MarkedLoop.rad t * θ') ^ 2) * cos_sq_add_sin_sq θ
  obtain ⟨k1, k2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 key
  have ht2 : t = 1 / 2 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 k1]
  have hθ'0 : θ' = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k2)).resolve_left
    (MarkedLoop.rad_pos t).ne'
  have hev : slideTurn =ᶠ[𝓝 t] fun _ => 0 := by
    have hm : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hm] with s hs
    rw [slideTurn, bend_eq_zero (by linarith [hs.1]), bend_eq_zero (by linarith [hs.2])]
    ring
  have : θ' = 2 * π := by
    simp [θ', hev.deriv_eq]
  linarith [pi_pos]

/-- Where the slid loop meets itself, the parameters are symmetric, and at the nearer end either
the parameter is `0` or the bend cancels the angle. -/
theorem eq_or_of_slideCurve_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : slideCurve u t = slideCurve u t') :
    t = t' ∨ ∃ τ, 0 ≤ τ ∧ τ < 3 / 32 ∧ (τ = 0 ∨ 1 + u * bend τ = 0) ∧
      ((t = τ ∧ t' = 1 - τ) ∨ (t' = τ ∧ t = 1 - τ)) := by
  rw [slideCurve, slideCurve, clamp_of_mem ht, clamp_of_mem ht'] at h
  obtain ⟨hr, k, hk⟩ := of_polarPoint_eq ht ht' h
  rcases eq_or_eq_of_rad_eq hr with rfl | rfl
  · exact Or.inl rfl
  by_cases hhalf : t = 1 / 2
  · exact Or.inl (by rw [hhalf]; norm_num)
  refine Or.inr ?_
  have main : ∀ τ : ℝ, 0 ≤ τ → τ < 1 / 2 → (∃ j : ℤ,
      MarkedLoop.phase τ + u * slideTurn τ -
        (MarkedLoop.phase (1 - τ) + u * slideTurn (1 - τ)) = 2 * π * j) →
      τ < 3 / 32 ∧ (τ = 0 ∨ 1 + u * bend τ = 0) := by
    rintro τ h0 h1 ⟨j, hj⟩
    rw [slideTurn_one_sub, slideTurn_of_le_half h1.le] at hj
    have hj' : 2 * τ * (1 + u * bend τ) = (j + 1 : ℤ) := by
      refine mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) ?_
      simp only [MarkedLoop.phase] at hj
      push_cast
      linear_combination hj
    have hb := bend_mem τ
    have hlt : |2 * τ * (1 + u * bend τ)| < 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * τ)]
      have : |1 + u * bend τ| ≤ 1 :=
        abs_le.2 ⟨by nlinarith [hu.1, hu.2, hb.1, hb.2], by nlinarith [hu.1, hb.2]⟩
      calc 2 * τ * |1 + u * bend τ| ≤ 2 * τ * 1 := mul_le_mul_of_nonneg_left this (by linarith)
        _ < 1 := by linarith
    rw [hj'] at hlt
    have hz : j + 1 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hz, Int.cast_zero, mul_eq_zero] at hj'
    rcases hj' with e | e
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · refine ⟨?_, Or.inr e⟩
      by_contra hge
      rw [bend_eq_zero (not_lt.1 hge), mul_zero, add_zero] at e
      exact one_ne_zero e
  rcases lt_or_gt_of_ne hhalf with hlt | hgt
  · obtain ⟨h1, h2⟩ := main t ht.1 hlt ⟨k, hk⟩
    exact ⟨t, ht.1, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := main (1 - t) ht'.1 (by linarith) ⟨-k, by
      rw [sub_sub_cancel]
      push_cast
      linarith⟩
    exact ⟨1 - t, ht'.1, h1, h2, Or.inr ⟨rfl, (sub_sub_cancel 1 t).symm⟩⟩

/-- The slid loop is back at the marked point at both ends. -/
theorem slideCurve_end (u : ℝ) : slideCurve u 0 = loop 0 ∧ slideCurve u 1 = loop 0 := by
  have e0 : slideTurn 0 = -(2 * π * bend 1) := by simp [slideTurn]
  have e1 : bend 1 = 0 := bend_eq_zero (by norm_num)
  have h0 : slideTurn 0 = 0 := by rw [e0, e1, mul_zero, neg_zero]
  have h1 : slideTurn 1 = 0 := by
    have := slideTurn_one_sub 0
    rw [sub_zero, h0, neg_zero] at this
    exact this
  have f0 : slideCurve u 0 = loop 0 := by
    rw [slideCurve, loop_eq_polarPoint, clamp_of_mem (left_mem_Icc.2 zero_le_one), h0, mul_zero,
      add_zero]
  refine ⟨f0, ?_⟩
  have f1 : slideCurve u 1 = loop 1 := by
    rw [slideCurve, loop_eq_polarPoint, clamp_of_mem (right_mem_Icc.2 zero_le_one), h1, mul_zero,
      add_zero]
  exact f1.trans (Subtype.ext MarkedLoop.loop_one_eq)

/-- Heights under which the slid loop is a tangle: far apart at the ends and where it meets
itself. -/
theorem isTangleParam_slide {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η)
    (hsep : ∀ τ : ℝ, 0 ≤ τ → τ < 3 / 32 → (τ = 0 ∨ 1 + u * bend τ = 0) →
      2 < |η τ - η (1 - τ)|) :
    IsTangleParam (𝓡∂ 2) ((puncturedOpens : Set punctured)ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve u) η 1) := by
  have h01 : 2 < |η 0 - η 1| := by simpa using hsep 0 le_rfl (by norm_num) (Or.inl rfl)
  refine isTangleParam_verticalArcs (γ := fun _ => slideCurve u) (η := fun _ => η)
    (r := fun _ => 1) (isBandFamily_fin_zero _ _) ?_
    (fun _ => contMDiffOn_slideCurve (U := fun _ : ℝ => u) (T := id) contDiff_const contDiff_id
      fun _ h => h)
    (fun _ t ht => mfderivWithin_slideCurve_ne_zero u ht) (fun _ => hη.contDiffOn)
    (fun _ => one_pos) ?_ (fun _ t ht => polarPoint_mem_boundary_iff ht _) (fun _ => ?_) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' h
    rcases eq_or_of_slideCurve_eq hu ht ht' h with e | ⟨τ, h0, h1, h2, e | e⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, e⟩
    · right
      rw [e.1, e.2]
      linarith [hsep τ h0 h1 h2]
    · right
      rw [e.1, e.2, abs_sub_comm]
      linarith [hsep τ h0 h1 h2]
  · have hm : loop 0 ∈ ((puncturedOpens : Set punctured)ᶜ) := by
      rw [mem_compl_iff, SetLike.mem_coe, mem_puncturedOpens_iff, not_not]
      exact MarkedLoop.loop_zero
    obtain ⟨e0, e1⟩ := slideCurve_end u
    exact ⟨e0 ▸ hm, e1 ▸ hm⟩
  · intro j j' t ht t' ht' _
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · exact Or.inr (by linarith)
    · exact Or.inr (by rw [abs_sub_comm]; linarith)
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

/-- The class does not change along a smooth family of slides and heights. -/
theorem mk_slide_eq (o : Orientation (𝓡∂ 2) punctured) {R : Type*} [CommRing R] (q : Rˣ)
    {U : ℝ → ℝ} {H : ℝ → ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2)
    (hpar : ∀ w ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((puncturedOpens : Set punctured)ᶜ)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (slideCurve (U w)) (H w) 1)) :
    MullerSkein.mk o ((puncturedOpens : Set punctured)ᶜ) R q
        (arcTangle (hpar 0 (left_mem_Icc.2 zero_le_one)) () ()) =
      MullerSkein.mk o ((puncturedOpens : Set punctured)ᶜ) R q
        (arcTangle (hpar 1 (right_mem_Icc.2 zero_le_one)) () ()) := by
  refine MullerSkein.mk_eq_of_isotopic o _ R q ⟨0, 1, fun _ i => i.elim0,
    fun w _ => verticalBand (slideCurve (U w)) (H w) 1, fun _ _ => (),
    ⟨fun i => i.elim0, fun _ => ?_⟩, hpar, ?_, ?_⟩
  · have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    exact (contMDiffOn_slideCurve (hU.comp contDiff_fst) hw fun p hp => hp.2.1).prodMk
      ((hH.comp (contDiff_fst.prodMk hw)).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contDiffOn.contMDiffOn
  · simp [arcTangle]
  · simp [arcTangle]

/-! ### The heights -/

/-- The heights of the loop with its second end raised up to `t = 27 / 32`. -/
def raisedHeight (t : ℝ) : ℝ :=
  4 * smoothTransition (5 / 2 - 16 * (1 - t))

/-- The heights of the crossed loop. -/
def crossHeight (t : ℝ) : ℝ :=
  4 * crossLowerZ (16 * t) + 4 * crossUpperZ (16 * (1 - t))

/-- The heights of the loop with its first end above. -/
def fallingHeight (t : ℝ) : ℝ :=
  4 * smoothTransition (1 - 16 * t)

/-- The heights of the crossing vanish away from the ends. -/
theorem crossZ_eq_zero {x : ℝ} (hx : 3 / 2 ≤ x) : crossUpperZ x = 0 ∧ crossLowerZ x = 0 := by
  have h : hill (16 * x - 22) = 0 :=
    hill_of_one_le (le_abs.2 (Or.inl (by linarith)))
  exact ⟨by rw [crossUpperZ, h, smoothTransition.zero_of_nonpos (by linarith), add_zero],
    by rw [crossLowerZ, h, neg_zero]⟩

/-- The heights of the crossed loop near the first end. -/
theorem crossHeight_of_le {t : ℝ} (ht : t ≤ 3 / 16) :
    crossHeight t = 4 * crossLowerZ (16 * t) ∧
      crossHeight (1 - t) = 4 * crossUpperZ (16 * t) := by
  constructor
  · rw [crossHeight, (crossZ_eq_zero (x := 16 * (1 - t)) (by linarith)).1]
    ring
  · rw [crossHeight, (crossZ_eq_zero (x := 16 * (1 - t)) (by linarith)).2, sub_sub_cancel]
    ring

/-- The gap of the raised loop near the marked point. -/
theorem raisedHeight_sub {τ : ℝ} (hτ : τ < 3 / 32) :
    raisedHeight τ - raisedHeight (1 - τ) = -4 := by
  rw [raisedHeight, raisedHeight, sub_sub_cancel,
    smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The gap of the crossed loop at the marked point and at the crossing is at most `-4`. -/
theorem crossHeight_sub_le {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ < 3 / 32)
    (h : τ = 0 ∨ 1 + bend τ = 0) : crossHeight τ - crossHeight (1 - τ) ≤ -4 := by
  obtain ⟨e1, e2⟩ := crossHeight_of_le (t := τ) (by linarith)
  rw [e1, e2]
  rcases h with rfl | h
  · have hh : hill (16 * (16 * (0 : ℝ)) - 22) = 0 := hill_of_one_le (by norm_num)
    simp only [crossLowerZ, crossUpperZ, hh]
    norm_num
  · have hx : 16 * τ = 11 / 8 := crossUpperY_eq_zero_iff.1 (by rw [bend] at h; linarith)
    have hh : hill (16 * (11 / 8 : ℝ) - 22) = 1 := by norm_num [hill]
    rw [hx]
    simp only [crossLowerZ, crossUpperZ, hh]
    norm_num [smoothTransition.zero_of_nonpos]

/-- The raised loop is a tangle for every slide. -/
theorem isTangleParam_raised {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) ((puncturedOpens : Set punctured)ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve u) raisedHeight 1) := by
  refine isTangleParam_slide hu ?_ fun τ _ h _ => ?_
  · exact contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
  · rw [raisedHeight_sub h]
    norm_num

/-- The crossing heights are smooth. -/
theorem contDiff_crossHeight : ContDiff ℝ ∞ crossHeight := by
  have hh : ContDiff ℝ ∞ fun x : ℝ => hill (16 * x - 22) :=
    contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl : ContDiff ℝ ∞ crossLowerZ := hh.neg
  have hu : ContDiff ℝ ∞ crossUpperZ :=
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).add hh
  exact (contDiff_const.mul (hl.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (hu.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

/-- The heights between the raised and the crossed ones give tangles on the crossed loop. -/
theorem isTangleParam_hill {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) ((puncturedOpens : Set punctured)ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve 1)
        (fun t => (1 - w) * raisedHeight t + w * crossHeight t) 1) := by
  refine isTangleParam_slide (right_mem_Icc.2 zero_le_one) ?_ fun τ h0 h1 h2 => ?_
  · exact (contDiff_const.mul (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))).add
      (contDiff_const.mul contDiff_crossHeight)
  · have a := raisedHeight_sub h1
    have b := crossHeight_sub_le h0 h1 (by simpa using h2)
    refine lt_abs.2 (Or.inr ?_)
    have a' := congrArg (fun z => (1 - w) * z) a
    beta_reduce at a'
    nlinarith [mul_le_mul_of_nonneg_left b hw.1]

/-! ### The loop in the chart -/

/-- The part of the loop away from the chart, with the heights of absolute value at most `1`. -/
def farPart : Set (punctured × ℝ) :=
  verticalBand loop (fun _ => 0) 1 '' (Icc (3 / 16 : ℝ) (13 / 16) ×ˢ Icc (-1 : ℝ) 1)

/-- Two ribbons over the graphs `x₁ = ∓ G x₀`, up to `x₀ = 3`, at the heights `Z` and `Z'`. -/
def ribbons (G Z Z' : ℝ → ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 ≤ 3 ∧ ((p.1.1 1 = -G (p.1.1 0) ∧ |p.2 - Z (p.1.1 0)| ≤ 1 / 4) ∨
    (p.1.1 1 = G (p.1.1 0) ∧ |p.2 - Z' (p.1.1 0)| ≤ 1 / 4))}

/-- The two ends of the slid loop in the chart. -/
theorem slideCurve_eq_chart (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 16)) :
    slideCurve u t = chart (pt (16 * t) (16 * t * -(1 + u * bend t))) ∧
      slideCurve u (1 - t) = chart (pt (16 * t) (16 * t * (1 + u * bend t))) := by
  have hcp : chartParam (max (16 * t) 0) = t := by
    rw [max_eq_left (by linarith [ht.1]), chartParam_eq (abs_le.2 ⟨by linarith [ht.1],
      by linarith [ht.2]⟩)]
    ring
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have ht2 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  constructor
  · unfold slideCurve chart
    rw [pt_val_zero, pt_val_one, hcp, clamp_of_mem ht1,
      slideTurn_of_le_half (by linarith [ht.2])]
    congr 1
    unfold MarkedLoop.phase
    ring
  · refine Subtype.ext (ClosedBall.ext ?_)
    unfold chart
    rw [slideCurve_val u ht2, pt_val_zero, pt_val_one, hcp, polarPoint_val ht1,
      slideTurn_one_sub, slideTurn_of_le_half (by linarith [ht.2])]
    unfold polarCurve
    rw [rad_one_sub]
    have e : MarkedLoop.phase (1 - t) + u * -(2 * π * t * bend t) =
        -π - π / 8 * (16 * t * (1 + u * bend t)) + 2 * π := by
      unfold MarkedLoop.phase
      ring
    rw [e, cos_add_two_pi, sin_add_two_pi]

/-- **The band over the slid loop**, at heights which vanish away from the ends, is the far part
of the loop together with two pinched ribbons. -/
theorem image_slideBand (u : ℝ) {η G Z Z' : ℝ → ℝ} (hmid : ∀ t ∈ Icc (3 / 16 : ℝ) (13 / 16), η t = 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) (3 / 16), G (16 * t) = 1 + u * bend t)
    (hZ : ∀ t ∈ Icc (0 : ℝ) (3 / 16), η t = 4 * Z (16 * t))
    (hZ' : ∀ t ∈ Icc (0 : ℝ) (3 / 16), η (1 - t) = 4 * Z' (16 * t)) :
    verticalBand (slideCurve u) η 1 '' bandRect =
      farPart ∪ pinch chart 1 0 1 '' ribbons G Z Z' := by
  have hfar : ∀ t ∈ Icc (3 / 16 : ℝ) (13 / 16), slideCurve u t = loop t := fun t ht => by
    rw [slideCurve, loop_eq_polarPoint, clamp_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      slideTurn, bend_eq_zero (by linarith [ht.1]), bend_eq_zero (by linarith [ht.2])]
    simp
  have hpinch : ∀ x y h : ℝ, 0 ≤ x →
      pinch chart 1 0 1 (pt x y, h) = (chart (pt x (x * y)), 4 * h) := fun x y h hx => by
    simp [pinch, blowDown, boxHeight, pt_val_zero, pt_val_one, max_eq_left hx]
  ext y
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hs' : |s / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_le.2 hs]
    simp only [verticalBand_apply, one_mul]
    rcases le_or_gt t (3 / 16) with h1 | h1
    · have htI : t ∈ Icc (0 : ℝ) (3 / 16) := ⟨ht.1, h1⟩
      refine Or.inr ⟨(pt (16 * t) (-G (16 * t)), Z (16 * t) + s / 4), ⟨?_, Or.inl ?_⟩, ?_⟩
      · rw [pt_val_zero, max_eq_left (by linarith [ht.1])]
        linarith
      · rw [pt_val_zero, pt_val_one, max_eq_left (by linarith [ht.1]), add_sub_cancel_left]
        exact ⟨rfl, hs'⟩
      · rw [hpinch _ _ _ (by linarith [ht.1]), hG t htI, (slideCurve_eq_chart u htI).1, hZ t htI]
        exact Prod.ext rfl (by ring)
    rcases le_or_gt t (13 / 16) with h2 | h2
    · refine Or.inl ⟨(t, s), ⟨⟨h1.le, h2⟩, hs⟩, ?_⟩
      simp [verticalBand, hfar t ⟨h1.le, h2⟩, hmid t ⟨h1.le, h2⟩]
    · have htI : 1 - t ∈ Icc (0 : ℝ) (3 / 16) := ⟨by linarith [ht.2], by linarith⟩
      refine Or.inr ⟨(pt (16 * (1 - t)) (G (16 * (1 - t))), Z' (16 * (1 - t)) + s / 4),
        ⟨?_, Or.inr ?_⟩, ?_⟩
      · rw [pt_val_zero, max_eq_left (by linarith [ht.2])]
        linarith
      · rw [pt_val_zero, pt_val_one, max_eq_left (by linarith [ht.2]), add_sub_cancel_left]
        exact ⟨rfl, hs'⟩
      · have e1 := (slideCurve_eq_chart u htI).2
        have e2 := hZ' _ htI
        rw [sub_sub_cancel] at e1 e2
        rw [hpinch _ _ _ (by linarith [ht.2]), hG _ htI, e1, e2]
        exact Prod.ext rfl (by ring)
  · rintro (⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨x, h⟩, ⟨hx, hp⟩, rfl⟩)
    · refine ⟨(t, s), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs⟩, ?_⟩
      simp [verticalBand, hfar t ht, hmid t ht]
    · have hx0 : 0 ≤ x.1 0 := x.2
      have htI : x.1 0 / 16 ∈ Icc (0 : ℝ) (3 / 16) := ⟨by positivity, by linarith⟩
      have e : 16 * (x.1 0 / 16) = x.1 0 := by ring
      have hxpt : x = pt (x.1 0) (x.1 1) := PuncturedHalfPlane.ext_val
        (by rw [pt_val_zero, max_eq_left hx0]) (by rw [pt_val_one])
      have hpx : pinch chart 1 0 1 (x, h) = (chart (pt (x.1 0) (x.1 0 * x.1 1)), 4 * h) :=
        (congrArg (fun z => pinch chart 1 0 1 (z, h)) hxpt).trans (hpinch _ _ h hx0)
      have g := hG _ htI
      obtain ⟨c1, c2⟩ := slideCurve_eq_chart u htI
      have z1 := hZ _ htI
      have z2 := hZ' _ htI
      rw [e] at g c1 c2 z1 z2
      rcases hp with ⟨hy, hh⟩ | ⟨hy, hh⟩ <;> simp only at hy hh
      · refine ⟨(x.1 0 / 16, 4 * (h - Z (x.1 0))), ⟨⟨htI.1, by linarith⟩, ?_⟩, ?_⟩
        · exact abs_le.1 (by rw [abs_mul]; norm_num; linarith)
        · rw [hpx, hy, g, verticalBand_apply, c1, z1]
          exact Prod.ext rfl (by ring)
      · refine ⟨(1 - x.1 0 / 16, 4 * (h - Z' (x.1 0))), ⟨⟨by linarith, by linarith [htI.1]⟩, ?_⟩,
          ?_⟩
        · exact abs_le.1 (by rw [abs_mul]; norm_num; linarith)
        · rw [hpx, hy, g, verticalBand_apply, c2, z2]
          exact Prod.ext rfl (by ring)

/-- The crossed ribbons are the crossed strands up to `x₀ = 3`. -/
theorem ribbons_cross :
    ribbons crossUpperY crossLowerZ crossUpperZ = crossStrands ∩ {p | p.1.1 0 ≤ 3} := by
  ext p
  simp only [ribbons, crossStrands, crossLowerY, crossUpperY, mem_ofPred_eq, mem_inter_iff,
    mem_union]
  tauto

/-- The straight ribbons with the first end above are the standard strands up to `x₀ = 3`. -/
theorem ribbons_end :
    ribbons (fun _ => 1) (fun x => smoothTransition (1 - x)) (fun _ => 0) =
      endStrands ∩ {p | p.1.1 0 ≤ 3} := by
  ext p
  simp only [ribbons, endStrands, mem_ofPred_eq, mem_inter_iff, mem_union, sub_zero]
  tauto

/-- The first coordinate of a pinched point is determined by it. -/
theorem val_zero_of_pinch_eq {p q : EuclideanHalfSpace 2 × ℝ}
    (h : pinch chart 1 0 1 p = pinch chart 1 0 1 q) : p.1.1 0 = q.1.1 0 := by
  have := (eq_of_chart_eq (congrArg Prod.fst h)).1
  simpa [blowDown_val_zero zero_le_one] using this

/-- The pinch is injective on the strands off the boundary line. -/
theorem eq_of_pinch_chart_eq {p q : EuclideanHalfSpace 2 × ℝ} (hpos : 0 < p.1.1 0)
    (h3 : p.1.1 0 ≤ 3) (hp : |p.1.1 1| ≤ 2) (hq : |q.1.1 1| ≤ 2)
    (h : pinch chart 1 0 1 p = pinch chart 1 0 1 q) : p = q := by
  have h0 := val_zero_of_pinch_eq h
  have hb := (eq_of_chart_eq (congrArg Prod.fst h)).2 (by
    rw [blowDown_val_one, blowDown_val_one, one_mul, one_mul, ← h0, ← mul_sub, abs_mul,
      abs_of_pos hpos]
    calc p.1.1 0 * |p.1.1 1 - q.1.1 1| ≤ 3 * 4 :=
          mul_le_mul h3 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by norm_num)
      _ < 16 := by norm_num)
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) hb
  simp only [blowDown_val_one, one_mul, ← h0] at h1
  have h2 := congrArg Prod.snd h
  simp only [pinch, boxHeight] at h2
  exact Prod.ext (PuncturedHalfPlane.ext_val h0 (mul_left_cancel₀ hpos.ne' h1)) (by linarith)

/-- The far part is closed. -/
theorem isClosed_farPart : IsClosed farPart :=
  (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((contMDiffOn_verticalArc
      (slideCurve_zero ▸ contMDiffOn_slideCurve (U := fun _ : ℝ => 0) (T := id)
        (s := Icc 0 1) contDiff_const contDiff_id fun _ h => h)
      contDiffOn_const).continuousOn.mono
      (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl)))).isClosed

/-- The far part does not meet the pinched pictures before `x₀ = 3`. -/
theorem pinch_notMem_farPart {p : EuclideanHalfSpace 2 × ℝ} (hp : p.1.1 0 < 3) :
    pinch chart 1 0 1 p ∉ farPart := by
  rintro ⟨⟨t, s⟩, ⟨ht, -⟩, e⟩
  have h := congrArg (fun y : punctured × ℝ => (y.1 : ClosedBall 2).val) e
  simp only [verticalBand, pinch, chart] at h
  rw [loop_eq_polarPoint, polarPoint_val ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    polarPoint_val (chartParam_mem_Icc (blowDown 1 p.1).2)] at h
  have hn := congrArg norm h
  rw [norm_polarCurve, norm_polarCurve, blowDown_val_zero zero_le_one, one_mul,
    chartParam_eq (abs_le.2 ⟨by linarith [(show (0 : ℝ) ≤ p.1.1 0 from p.1.2)], by linarith⟩)] at hn
  rcases eq_or_eq_of_rad_eq hn with e | e
  · linarith [ht.1]
  · linarith [ht.2]

/-! ### The crossing -/

/-- The ball of the crossing lies before `x₀ = 7 / 4`. -/
theorem crossModel_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    1 ≤ (crossModel p).1.1 0 ∧ (crossModel p).1.1 0 ≤ 7 / 4 ∧ |(crossModel p).1.1 1| ≤ 2 := by
  obtain ⟨e0, e1, -⟩ := crossModel_val hp
  obtain ⟨h0, h0'⟩ := abs_le.1 (hp 0)
  obtain ⟨h1, h1'⟩ := abs_le.1 (hp 1)
  refine ⟨by rw [e0]; linarith, by rw [e0]; linarith, ?_⟩
  rw [e1]
  refine (abs_twistCoord_lt _ _).le.trans ?_
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- **The crossed loop resolved**: it has `q⁻¹` times the class of the falling loop. -/
theorem mk_crossed_eq {R : Type*} [CommRing R] (q : Rˣ) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|)
    (hgt : h₁ < h₀) :
    MullerSkein.mk ((ClosedBall.orientation 2).restrictOpens punctured)
        ((puncturedOpens : Set punctured)ᶜ) R q
        (arcTangle (isTangleParam_hill (right_mem_Icc.2 zero_le_one)) () ()) =
      ((q⁻¹ : Rˣ) : R) • MullerSkein.mk ((ClosedBall.orientation 2).restrictOpens punctured)
        ((puncturedOpens : Set punctured)ᶜ) R q (loopTangle h₀ h₁ hh) := by
  set o := (ClosedBall.orientation 2).restrictOpens punctured
  set P : Set punctured := (puncturedOpens : Set punctured)ᶜ
  have hp := isTangleParam_hill (right_mem_Icc.2 zero_le_one)
  set T := arcTangle hp () () with hTdef
  have hη : (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) = crossHeight := by
    funext t
    ring
  have hmid : ∀ t ∈ Icc (3 / 16 : ℝ) (13 / 16), crossHeight t = 0 := fun t ht => by
    rw [crossHeight, (crossZ_eq_zero (x := 16 * t) (by linarith [ht.1])).2,
      (crossZ_eq_zero (x := 16 * (1 - t)) (by linarith [ht.2])).1]
    ring
  have hset : T.1.1 = farPart ∪ pinch chart 1 0 1 '' (crossStrands ∩ {p | p.1.1 0 ≤ 3}) := by
    rw [hTdef, arcTangle_bands, hη, ← ribbons_cross]
    exact image_slideBand 1 hmid (fun t _ => by rw [bend]; ring)
      (fun t ht => (crossHeight_of_le ht.2).1) (fun t ht => (crossHeight_of_le ht.2).2)
  let M : Set (EuclideanHalfSpace 2 × ℝ) := crossModel '' standardBall
  have hM : ∀ p ∈ M, 1 ≤ p.1.1 0 ∧ p.1.1 0 ≤ 7 / 4 ∧ |p.1.1 1| ≤ 2 := by
    rintro _ ⟨p, hp, rfl⟩
    exact crossModel_mem hp
  have hMW : ∀ p ∈ M, pinch chart 1 0 1 p ∉ farPart := fun p hp =>
    pinch_notMem_farPart (by linarith [(hM p hp).2.1])
  have hstr : ∀ p ∈ crossStrands, |p.1.1 1| ≤ 2 := by
    intro p hp
    have := abs_crossUpperY_le_one (p.1.1 0)
    rcases hp with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]
      linarith
    · rw [e, crossLowerY, abs_neg]
      exact this.trans one_le_two
  have hφimg : ∀ s : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => pinch chart 1 0 1 (crossModel p)) '' s = pinch chart 1 0 1 '' (crossModel '' s) :=
    fun s => (image_image _ _ _).symm
  -- in the ball: the standard crossing
  have hball : T.1.1 ∩ (fun p => pinch chart 1 0 1 (crossModel p)) '' standardBall =
      (fun p => pinch chart 1 0 1 (crossModel p)) '' (ribbonCrossing ∩ standardBall) := by
    rw [hφimg, hφimg, hset, ← crossStrands_inter_image_crossModel]
    ext y
    constructor
    · rintro ⟨hy | ⟨p, ⟨hp, -⟩, e⟩, x, hx, rfl⟩
      · exact absurd hy (hMW x hx)
      · obtain ⟨h1, h2, h3⟩ := hM x hx
        exact ⟨x, ⟨(eq_of_pinch_chart_eq (by linarith) (by linarith) h3 (hstr p hp) e.symm) ▸ hp,
          hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxM⟩, rfl⟩
      exact ⟨Or.inr ⟨x, ⟨hx, show x.1.1 0 ≤ 3 by linarith [(hM x hxM).2.1]⟩, rfl⟩, x, hxM, rfl⟩
  -- replacing the ball by a smoothing
  have hsurg : ∀ s ⊆ M, T.1.1 \ pinch chart 1 0 1 '' M ∪ pinch chart 1 0 1 '' s =
      farPart ∪ pinch chart 1 0 1 '' ((crossStrands \ M ∪ s) ∩ {p | p.1.1 0 ≤ 3}) := by
    intro s hs
    rw [hset]
    ext y
    constructor
    · rintro (⟨hy | ⟨p, ⟨hp, hp3⟩, rfl⟩, hyM⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨p, ⟨Or.inl ⟨hp, fun hpM => hyM ⟨p, hpM, rfl⟩⟩, hp3⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨Or.inr hp, show p.1.1 0 ≤ 3 by linarith [(hM p (hs hp)).2.1]⟩, rfl⟩
    · rintro (hy | ⟨p, ⟨⟨hp, hpM⟩ | hp, hp3⟩, rfl⟩)
      · exact Or.inl ⟨Or.inl hy, fun ⟨x, hx, e⟩ => hMW x hx (e ▸ hy)⟩
      · refine Or.inl ⟨Or.inr ⟨p, ⟨hp, hp3⟩, rfl⟩, ?_⟩
        rintro ⟨x, hx, e⟩
        obtain ⟨h1, h2, h3⟩ := hM x hx
        exact hpM (eq_of_pinch_chart_eq (by linarith) (by linarith) h3 (hstr p hp) e ▸ hx)
      · exact Or.inr ⟨p, hp, rfl⟩
  -- the two strips
  have hstrip : ∀ x ∈ Icc (1 : ℝ) (7 / 4), ∀ s : ℝ,
      verticalBand (slideCurve 1) (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) 1
          (x / 16, s) = pinch chart 1 0 1 (pt x (crossLowerY x), crossLowerZ x + s / 4) ∧
      verticalBand (slideCurve 1) (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) 1
          (1 - x / 16, s) = pinch chart 1 0 1 (pt x (crossUpperY x), crossUpperZ x + s / 4) := by
    intro x hx s
    have htI : x / 16 ∈ Icc (0 : ℝ) (3 / 16) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨c1, c2⟩ := slideCurve_eq_chart 1 htI
    obtain ⟨z1, z2⟩ := crossHeight_of_le htI.2
    have e : 16 * (x / 16) = x := by ring
    rw [e] at c1 c2 z1 z2
    simp only [verticalBand_apply, c1, c2, z1, z2, pinch, blowDown, boxHeight, pt_val_zero,
      pt_val_one, max_eq_left (zero_le_one.trans hx.1), bend, crossLowerY, crossUpperY, e]
    constructor <;> refine Prod.ext (congrArg chart (pt_eq_iff.2 ⟨by ring_nf, by ring⟩)) (by ring)
  obtain ⟨TA, TB, hA, hB, -, -, htriple⟩ :=
    StatedTangle.exists_isSkeinTriple_of_strips (c := fun i : Fin 0 => i.elim0)
      (a := fun _ : Fin 1 => verticalBand (slideCurve 1)
        (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) 1)
      (Tp := T) (o := o) hp rfl
      (isOrientedBall_pinch (c := 0) isOrientedHalfDisc_chart one_pos le_rfl one_pos)
      (ko := Sum.inr 0) (ku := Sum.inr 0)
      (so := 1 + -1 / 16 * (11 / 8)) (co := -1 / 16 / 16)
      (su := 1 / 16 * (11 / 8)) (cu := -(1 / 16) / 16)
      (e := 1) (by norm_num) (by norm_num) abs_one
      (fun x hx s hs => by
        have hx' : 11 / 8 + x / 16 ∈ Icc (1 : ℝ) (7 / 4) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, ?_⟩
        rw [one_mul, crossModel_overRibbon (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) s]
        simp only [Sum.elim_inr]
        rw [show 1 + -1 / 16 * (11 / 8) + -1 / 16 / 16 * x = 1 - (11 / 8 + x / 16) / 16 by ring]
        exact (hstrip _ hx' s).2)
      (fun y hy s hs => by
        have hy' : 11 / 8 - y / 16 ∈ Icc (1 : ℝ) (7 / 4) :=
          ⟨by linarith [hy.2], by linarith [hy.1]⟩
        refine ⟨⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, ?_⟩
        rw [one_mul, crossModel_underRibbon (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) s]
        simp only [Sum.elim_inr]
        rw [show 1 / 16 * (11 / 8) + -(1 / 16) / 16 * y = (11 / 8 - y / 16) / 16 by ring]
        exact (hstrip _ hy' s).1)
      hball
  rw [hφimg, hφimg, hsurg _ (image_mono inter_subset_right),
    crossStrands_diff_union_bSmoothing, ← ribbons_end] at hB
  rw [hφimg, hφimg, hsurg _ (image_mono inter_subset_right),
    crossStrands_diff_union_aSmoothing] at hA
  -- the smoothing with the falling loop
  have hf : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve 0) fallingHeight 1) := by
    refine isTangleParam_slide (left_mem_Icc.2 zero_le_one)
      (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))) fun τ h0 h1 h => ?_
    obtain rfl : τ = 0 := h.resolve_right (by simp)
    norm_num [fallingHeight, smoothTransition.zero_of_nonpos]
  have hTB : TB = arcTangle hf () () := by
    refine StatedTangle.ext_of_fst_eq (hB.trans ?_)
    rw [arcTangle_bands, image_slideBand 0 (fun t ht => ?_) (fun t _ => ?_) (fun t _ => ?_)
      (fun t ht => ?_)]
    · rw [fallingHeight, smoothTransition.zero_of_nonpos (by linarith [ht.1]), mul_zero]
    · simp
    · rfl
    · rw [fallingHeight, smoothTransition.zero_of_nonpos (by linarith [ht.2])]
  have hclass : MullerSkein.mk o P R q TB = MullerSkein.mk o P R q (loopTangle h₀ h₁ hh) := by
    rw [hTB]
    refine congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) ?_
    simp only [slideCurve_zero] at hf ⊢
    refine class_arcTangle_verticalBand_eq_of_order hf _ (fun t ht t' ht' hne e => ?_)
      (fun _ => ?_) () ()
    · rcases MarkedLoop.eq_of_loop_eq ht ht' (congrArg Subtype.val e) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h hne
      all_goals norm_num [fallingHeight, smoothTransition.zero_of_nonpos]
      all_goals linarith
    · norm_num [fallingHeight, smoothTransition.zero_of_nonpos]
      linarith
  rw [MullerSkein.mk_skein o P R q htriple, hclass]
  -- the other smoothing has a trivial arc
  have harc : crossArc ∩ {p | p.1.1 0 ≤ 3} = crossArc := by
    refine inter_eq_left.2 fun p ⟨s, h0, _⟩ => ?_
    show p.1.1 0 ≤ 3
    linarith [one_le_smoothAbs s]
  rw [union_inter_distrib_right, harc, image_union, ← union_assoc] at hA
  set K : Set (EuclideanHalfSpace 2 × ℝ) := (fun v : (ℝ × ℝ) × ℝ => (pt v.1.1 v.1.2, v.2)) ''
    ((Icc (23 / 16) 3 ×ˢ Icc (-2) 2) ×ˢ Icc (-1) 1)
  have hcap : crossCap ∩ {p | p.1.1 0 ≤ 3} ⊆ K := by
    rintro p ⟨⟨s, h0, h1, h2⟩, h3⟩
    refine ⟨((p.1.1 0, p.1.1 1), p.2), ⟨⟨⟨?_, h3⟩, abs_le.1 ?_⟩, abs_le.1 (h2.trans (by norm_num))⟩,
      Prod.ext (PuncturedHalfPlane.ext_val ?_ ?_) rfl⟩
    · linarith [one_le_smoothAbs s]
    · rw [h1]
      refine (abs_twistCoord_lt _ _).le.trans ?_
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    · rw [pt_val_zero, max_eq_left p.1.2]
    · rw [pt_val_one]
  have hsep : Disjoint (pinch chart 1 0 1 '' arcBox) (pinch chart 1 0 1 '' K) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', ⟨v, hv, rfl⟩, e⟩
    have h0 : v.1.1 ≤ p.1.1 0 := by
      rw [← val_zero_of_pinch_eq e, pt_val_zero]
      exact le_max_left _ _
    linarith [hp.1, hv.1.1.1]
  have hboxW : Disjoint (pinch chart 1 0 1 '' arcBox) farPart := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact pinch_notMem_farPart (hp.1.trans_lt (by norm_num))
  set C : Set (punctured × ℝ) := farPart ∪ pinch chart 1 0 1 '' (crossCap ∩ {p | p.1.1 0 ≤ 3})
  have hCsub : C ⊆ farPart ∪ pinch chart 1 0 1 '' K :=
    union_subset_union_right _ (image_mono hcap)
  have hCcl : IsClosed C := by
    have hTA : IsClosed TA.1.1 := by
      obtain ⟨_, _, _, _, _, hpA, hBA, -⟩ := TA.2
      rw [hBA, bandSystemSet_eq_iUnion_tangleBand]
      exact isClosed_iUnion_of_finite hpA.isClosed_tangleBand
    have hcont : Continuous (pinch chart 1 0 1) := by
      refine (contMDiff_chart.continuous.comp ?_).prodMk ?_
      · exact (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
      · unfold boxHeight
        fun_prop
    have hbox : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
      ((((𝓡∂ 2).continuous_symm).comp (by fun_prop)).prodMk continuous_snd)
    convert hTA.inter (isClosed_farPart.union (hbox.image hcont).isClosed) using 1
    rw [hA]
    refine Subset.antisymm (fun y hy => ⟨Or.inl hy, hCsub hy⟩) ?_
    rintro y ⟨hy | hy, hy'⟩
    · exact hy
    · rcases hy' with hy' | hy'
      · exact Or.inl hy'
      · exact absurd hy' (disjoint_left.1 hsep (pinch_crossArc_subset _ _ _ _ hy))
  rw [mk_eq_zero_of_pinch_crossArc R q isOrientedHalfDisc_chart one_pos le_rfl one_pos hCcl
    ((disjoint_union_right.2 ⟨hboxW, hsep⟩).mono_right hCsub) hA, smul_zero, zero_add]

/-- **The exchange of the two ends of the loop**: the class of a rising loop is `q⁻¹` times the
class of a falling one. -/
theorem mk_loopTangle_of_lt_eq {R : Type*} [CommRing R] (q : Rˣ) {h₀ h₁ k₀ k₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) (hk : 2 < |k₀ - k₁|) (hgt : k₁ < k₀) :
    MullerSkein.mk ((ClosedBall.orientation 2).restrictOpens punctured)
        ((puncturedOpens : Set punctured)ᶜ) R q (loopTangle h₀ h₁ hh) =
      ((q⁻¹ : Rˣ) : R) • MullerSkein.mk ((ClosedBall.orientation 2).restrictOpens punctured)
        ((puncturedOpens : Set punctured)ᶜ) R q (loopTangle k₀ k₁ hk) := by
  set o := (ClosedBall.orientation 2).restrictOpens punctured
  set P : Set punctured := (puncturedOpens : Set punctured)ᶜ
  have h1 := mk_slide_eq o (R := R) q (U := id) (H := fun _ => raisedHeight) contDiff_id
    ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      fun t : ℝ => 5 / 2 - 16 * (1 - t)))).comp contDiff_snd) fun w hw => isTangleParam_raised hw
  have h2 := mk_slide_eq o (R := R) q (U := fun _ => 1)
    (H := fun w t => (1 - w) * raisedHeight t + w * crossHeight t) contDiff_const
    (((contDiff_const.sub contDiff_fst).mul ((contDiff_const.mul (smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 5 / 2 - 16 * (1 - t)))).comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_crossHeight.comp contDiff_snd))) fun w hw => isTangleParam_hill hw
  have h12 : ∀ (hr : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve 0) raisedHeight 1)),
      MullerSkein.mk o P R q (arcTangle hr () ()) = MullerSkein.mk o P R q
        (arcTangle (isTangleParam_hill (right_mem_Icc.2 zero_le_one)) () ()) := by
    intro hr
    refine (h1.trans ?_).trans h2
    refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
    simp [arcTangle]
  have hr := isTangleParam_raised (left_mem_Icc.2 zero_le_one)
  rw [← mk_crossed_eq q hk hgt, ← h12 hr]
  refine congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) ?_
  simp only [slideCurve_zero] at hr ⊢
  have e : raisedHeight 0 - raisedHeight (1 - 0) = -4 := raisedHeight_sub (by norm_num)
  rw [sub_zero] at e
  refine class_arcTangle_verticalBand_eq_of_order _ hr (fun t ht t' ht' hne h => ?_) (fun _ => ?_)
    () ()
  · rcases MarkedLoop.eq_of_loop_eq ht ht' (congrArg Subtype.val h) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h hne
    all_goals nlinarith
  · nlinarith

/-- **Muller's boundary skein relation for the loop around the puncture**: `v` times a rising
loop is `v⁻¹` times a falling one. -/
theorem smul_mk_loopTangle_eq {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ k₀ k₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) (hk : 2 < |k₀ - k₁|) (hgt : k₁ < k₀) :
    (v : R) • MullerSkein.mk ((ClosedBall.orientation 2).restrictOpens punctured)
        ((puncturedOpens : Set punctured)ᶜ) R (v ^ 2) (loopTangle h₀ h₁ hh) =
      ((v⁻¹ : Rˣ) : R) • MullerSkein.mk ((ClosedBall.orientation 2).restrictOpens punctured)
        ((puncturedOpens : Set punctured)ᶜ) R (v ^ 2) (loopTangle k₀ k₁ hk) := by
  rw [mk_loopTangle_of_lt_eq (v ^ 2) hh hlt hk hgt, smul_smul, ← Units.val_mul, pow_two,
    mul_inv, mul_inv_cancel_left]

end PuncturedLoop

end Skein
