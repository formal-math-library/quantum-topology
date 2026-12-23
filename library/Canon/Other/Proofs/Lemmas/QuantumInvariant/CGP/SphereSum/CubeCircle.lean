import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WidthMap
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCubes
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming

/-!
# The flat circle round a straight row

A circle of framing number zero in the horizontal plane of the cube of drawings, round a straight
row at places in `(-3/4, 3/4)`, leans into the circle of the drawing of the encircling without
meeting the row, its width being moved so that the lanes of that drawing go to the places.

## Main definitions

* `Canon.CubeCircle.leanLink`: the circle leaned by a weight in `[0, 1]`.
* `Canon.CubeCircle.warpLink`: the leaned circle moved in the width.

## Main results

* `Canon.SpaceRibbonGraph.exists_encircled_row`
-/

noncomputable section

open CategoryTheory Set Function Real
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.Encircled CylinderProfile
open Skein.RibbonExamples (Space framedPoint velocityWithin_eq)

namespace CubeCircle

/-- The flat circle of the cube leaned by the weight `w`. -/
def leanCurve (w t : ℝ) : Space :=
  !₂[3 / 4 * cos (2 * π * t), w * ((4 * cos (2 * π * t) - 3 * sin (2 * π * t)) / 20),
    -(3 / 4 * sin (2 * π * t))]

/-- The framing of the leaned circle, radial for `w = 0` and planar for `w = 1`. -/
def leanField (w t : ℝ) : Space :=
  (1 - w) • !₂[cos (2 * π * t), 0, -sin (2 * π * t)] + w • chartField t

lemma hasDerivAt_leanCurve (w t : ℝ) : HasDerivAt (leanCurve w)
    !₂[-(3 / 2 * π * sin (2 * π * t)),
      w * (-(π / 10) * (3 * cos (2 * π * t) + 4 * sin (2 * π * t))),
      -(3 / 2 * π * cos (2 * π * t))] t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact hasDerivAt_coords ((h.cos.const_mul (3 / 4 : ℝ)).congr_deriv (by ring))
    ((((h.cos.const_mul 4).sub (h.sin.const_mul 3)).div_const 20).const_mul w |>.congr_deriv
      (by ring))
    ((h.sin.const_mul (3 / 4 : ℝ)).fun_neg.congr_deriv (by ring))

lemma ne_smul_leanField {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (t c : ℝ) :
    leanField w t ≠ c • deriv (leanCurve w) t := by
  rw [(hasDerivAt_leanCurve w t).deriv]
  intro h
  have e0 := congrArg (fun x : Space => x 0) h
  have e1 := congrArg (fun x : Space => x 1) h
  have e2 := congrArg (fun x : Space => x 2) h
  simp [leanField, chartField] at e0 e1 e2
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  set k := -tiltSlope t with hk
  have hk' : k = 3 / 20 * π * (4 * S + 3 * C) := by
    simp only [hk, tiltSlope, neg_neg, S, C]
  have hpy : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
  have e0' : (1 - w) * C + w * k = -(c * (3 / 2 * π) * S) := by
    rw [hk]; linear_combination e0
  have e2' : (1 - w) * S = c * (3 / 2 * π) * C := by linear_combination e2
  have e1' : w * (16 / 9 * π * S) = c * w * (2 / 3 * k) := by
    rw [hk']; linear_combination e1
  have hA : (1 - w) + w * k * C = 0 := by
    linear_combination C * e0' + S * e2' - (1 - w) * hpy
  have hB : c * (3 / 2 * π) = -(w * k * S) := by
    linear_combination S * e0' - C * e2' - c * (3 / 2 * π) * hpy
  rcases hw.1.eq_or_lt with hw0 | hw0
  · rw [← hw0] at hA
    norm_num at hA
  have hS : S = 0 := by
    have : w * S * (4 * π ^ 2 + w * k ^ 2) = 0 := by
      linear_combination 9 / 4 * π * e1' + w * k * hB
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by positivity))).resolve_left
      hw0.ne'
  have hC : C ^ 2 = 1 := by simpa [hS] using hpy
  rw [hk', hS] at hA
  nlinarith [pi_gt_three, hw.1, hw.2, mul_pos hw0 pi_pos]

/-- The leaned circle with its framing, as a link of one component. -/
def leanLink (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : SpatialFramedLink where
  numComponents := 1
  curve _ := leanCurve w
  smooth _ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [leanCurve] <;> fun_prop
  periodic _ t := by simp [leanCurve, mul_add]
  deriv_ne_zero _ t h := by
    rw [(hasDerivAt_leanCurve w t).deriv] at h
    have e0 := congrArg (fun x : Space => x 0) h
    have e2 := congrArg (fun x : Space => x 2) h
    simp [pi_ne_zero] at e0 e2
    simpa [e0, e2] using sin_sq_add_cos_sq (2 * π * t)
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim (α := Fin 1) i j, exists_int_of_strictMono
      (a := fun t => 2 * π * t) (strictMono_id.const_mul two_pi_pos) (fun t => by ring) ?_ ?_⟩
    · simpa [leanCurve] using congrArg (fun x : Space => x 0) h
    · simpa [leanCurve] using congrArg (fun x : Space => x 2) h
  framing _ := leanField w
  isFraming _ :=
    { smooth := (ContDiff.const_smul (1 - w) (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp <;> fun_prop)).add
          ((isPlanarFraming_chartField true).smooth.const_smul w)
      periodic := fun t => by
        simp only [leanField, (isPlanarFraming_chartField true).periodic t]
        simp [mul_add]
      ne_smul_deriv := ne_smul_leanField hw }

/-- The radially framed flat circle of the cube has framing number zero. -/
lemma framingNumber_leanLink_zero (i : Fin 1) :
    (leanLink 0 ⟨le_rfl, zero_le_one⟩).framingNumber i = 0 := by
  refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ ?_
  set σ := smoothTransition
  let θ : ℝ → ℝ := fun u => π / 2 * σ u
  let ρ : ℝ → ℝ := fun u => 1 - σ u / 4
  let Γ : ℝ → ℝ → Space := fun u t => !₂[ρ u * cos (2 * π * t),
    ρ u * (cos (θ u) * sin (2 * π * t)), -(ρ u * (sin (θ u) * sin (2 * π * t)))]
  let W : ℝ → ℝ → Space := fun u t => !₂[sin (θ u) * cos (2 * π * t),
    cos (θ u) * sin (θ u) + sin (θ u) * (cos (θ u) * sin (2 * π * t)),
    cos (θ u) * cos (θ u) - sin (θ u) * (sin (θ u) * sin (2 * π * t))]
  have hσ : ∀ u, 0 ≤ σ u ∧ σ u ≤ 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hρ : ∀ u, 0 < ρ u := fun u => by simp only [ρ]; linarith [(hσ u).2]
  have hs : ContDiff ℝ ∞ σ := smoothTransition.contDiff
  have hd : ∀ u t, HasDerivAt (Γ u) !₂[-(2 * π * ρ u * sin (2 * π * t)),
      2 * π * ρ u * (cos (θ u) * cos (2 * π * t)),
      -(2 * π * ρ u * (sin (θ u) * cos (2 * π * t)))] t := fun u t => by
    have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact hasDerivAt_coords ((h.cos.const_mul (ρ u)).congr_deriv (by ring))
      (((h.sin.const_mul (cos (θ u))).const_mul (ρ u)).congr_deriv (by ring))
      (((h.sin.const_mul (sin (θ u))).const_mul (ρ u)).fun_neg.congr_deriv (by ring))
  have h := HasPushOffLinking.of_family (Γ := Γ) (W := W) (k := 0) ?_ ?_ (fun u t => by
      simp [Γ, mul_add]) ?_ ?_ ?_ ?_
  · have e1 : Γ 1 = (leanLink 0 ⟨le_rfl, zero_le_one⟩).curve i := funext fun t => by
      ext j
      fin_cases j <;> simp [Γ, leanLink, leanCurve, ρ, θ, σ] <;> norm_num
    have e2 : W 1 = (leanLink 0 ⟨le_rfl, zero_le_one⟩).framing i := funext fun t => by
      ext j
      fin_cases j <;> simp [W, leanLink, leanField, θ, σ]
    rwa [e1, e2] at h
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [Γ, Function.uncurry, ρ, θ] <;> fun_prop
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [W, Function.uncurry, θ] <;> fun_prop
  · intro u s t h
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    have e2 := congrArg (fun x : Space => x 2) h
    simp [Γ, (hρ u).ne'] at e0 e1 e2
    refine exists_int_of_strictMono (a := fun t => 2 * π * t)
      (strictMono_id.const_mul two_pi_pos) (fun t => by ring) e0 ?_
    rcases e1 with e1 | e1
    · exact e1
    · rcases e2 with e2 | e2
      · exact e2
      · simpa [e1, e2] using sin_sq_add_cos_sq (θ u)
  · intro u t h
    rw [(hd u t).deriv] at h
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    have e2 := congrArg (fun x : Space => x 2) h
    simp [(hρ u).ne', pi_ne_zero] at e0 e1 e2
    have hc : cos (2 * π * t) = 0 := by
      rcases e1 with e1 | e1
      · rcases e2 with e2 | e2
        · simpa [e1, e2] using sin_sq_add_cos_sq (θ u)
        · exact e2
      · exact e1
    simpa [e0, hc] using sin_sq_add_cos_sq (2 * π * t)
  · intro u
    refine ⟨contDiff_euclidean.2 fun j => ?_, fun t => by simp [W, mul_add], fun t c h => ?_⟩
    · fin_cases j <;> simp [W] <;> fun_prop
    rw [(hd u t).deriv] at h
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    have e2 := congrArg (fun x : Space => x 2) h
    simp [W] at e0 e1 e2
    set C := cos (2 * π * t)
    set S := sin (2 * π * t)
    set a := cos (θ u)
    set b := sin (θ u)
    have hab : b ^ 2 + a ^ 2 = 1 := sin_sq_add_cos_sq _
    have hpy : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
    have ha : a = 0 := by linear_combination b * e1 + a * e2 - a * hab
    have hb : b = 0 := by
      linear_combination C * e0 + a * S * e1 - b * S * e2 - b * hpy -
        (b * S ^ 2 - c * (2 * π * ρ u) * S * C) * hab
    simp [ha, hb] at hab
  · have e1 : Γ 0 = (flat (fun _ => π) 0 contDiff_const (by simp)).curve true :=
      funext fun t => by
        ext j
        fin_cases j <;> simp [Γ, flat, CylinderProfile.curve, point, side, ρ, θ, σ]
    have e2 : W 0 = fun _ => !₂[0, 0, 1] := funext fun t => by
      ext j
      fin_cases j <;> simp [W, θ, σ]
    rw [e1, e2]
    exact hasPushOffLinking_flat_up true _ 0 contDiff_const (by simp)

lemma leanCurve_one (t : ℝ) : leanCurve 1 t = circlePoint true t := by
  ext i
  fin_cases i <;> simp [leanCurve, circlePoint, side]

lemma leanField_one : leanField 1 = chartField := funext fun t => by simp [leanField]

/-- The leaned circles keep off the places of a row. -/
lemma leanCurve_mem {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    leanCurve w t ∈ modelBox ∧ (leanCurve w t 2 = 0 → |leanCurve w t 0| = 3 / 4) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · have h1 := abs_le.1 (abs_cos_le_one (2 * π * t))
    have h2 := abs_le.1 (abs_sin_le_one (2 * π * t))
    rw [abs_lt]
    fin_cases i <;> simp [leanCurve] <;> constructor <;> nlinarith [hw.1, hw.2]
  · simp [leanCurve] at h ⊢
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h] at this
    have : |cos (2 * π * t)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      simp [show cos (2 * π * t) ^ 2 = 1 by linarith]
    simp [this]; norm_num

/-- The point at a width moved by `g` has the moved velocity. -/
lemma hasDerivAt_widthMap {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ → Space} {c' : Space} {t : ℝ}
    (hc : HasDerivAt c c' t) :
    HasDerivAt (fun u => widthMap g (c u)) !₂[deriv g (c t 0) * c' 0, c' 1, c' 2] t := by
  have hp : ∀ i : Fin 3, HasDerivAt (fun u => c u i) (c' i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hc
  exact hasDerivAt_coords ((hg.differentiable (by simp) (c t 0)).hasDerivAt.comp t (hp 0))
    (hp 1) (hp 2)

/-- The framing of the leaned circle moved in the width by `g`. -/
def warpField (g : ℝ → ℝ) (w t : ℝ) : Space :=
  !₂[deriv g (leanCurve w t 0) * leanField w t 0, leanField w t 1, leanField w t 2]

/-- The leaned circle with its framing, moved in the width by `g`. -/
def warpLink {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ s, 0 < deriv g s) (w : ℝ)
    (hw : w ∈ Icc (0 : ℝ) 1) : SpatialFramedLink where
  numComponents := 1
  curve _ t := widthMap g (leanCurve w t)
  smooth i := (contMDiff_widthMap hg).contDiff.comp ((leanLink w hw).smooth i)
  periodic i t := congrArg (widthMap g) ((leanLink w hw).periodic i t)
  deriv_ne_zero i t h := by
    have hc := hasDerivAt_leanCurve w t
    rw [(hasDerivAt_widthMap hg hc).deriv] at h
    refine (leanLink w hw).deriv_ne_zero i t (hc.deriv.trans (PiLp.ext fun k => ?_))
    have e := congrArg (fun x : Space => x k) h
    fin_cases k <;> simp [(hg' _).ne'] at e ⊢ <;> exact e
  eq_imp i j s t h := (leanLink w hw).eq_imp i j s t (widthMap_injective hg' h)
  framing _ := warpField g w
  isFraming i :=
    { smooth := by
        have hF : ContDiff ℝ ∞ (leanField w) := ((leanLink w hw).isFraming i).smooth
        have hcurve : ContDiff ℝ ∞ fun t => leanCurve w t 0 :=
          (contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).comp ((leanLink w hw).smooth i)
        refine contDiff_euclidean.2 fun k => ?_
        fin_cases k
        exacts [((contDiff_infty_iff_deriv.1 hg).2.comp hcurve).mul (contDiff_euclidean.1 hF 0),
          contDiff_euclidean.1 hF 1, contDiff_euclidean.1 hF 2]
      periodic := fun t => by
        have hF : leanField w (t + 1) = leanField w t := ((leanLink w hw).isFraming i).periodic t
        have hc : leanCurve w (t + 1) = leanCurve w t := (leanLink w hw).periodic i t
        simp only [warpField, hF, hc]
      ne_smul_deriv := fun t c h => by
        have hc := hasDerivAt_leanCurve w t
        rw [(hasDerivAt_widthMap hg hc).deriv] at h
        refine ne_smul_leanField hw t c ?_
        rw [hc.deriv]
        refine PiLp.ext fun k => ?_
        have e := congrArg (fun x : Space => x k) h
        fin_cases k <;> simp [warpField] at e ⊢
        · rw [mul_left_comm] at e
          exact mul_left_cancel₀ (hg' _).ne' (by linear_combination e)
        all_goals exact e }

private lemma strictMono_cons_snoc {m : ℕ} {u : Fin m → ℝ} {a : ℝ} (hu : StrictMono u)
    (ha : 0 < a) (hb : ∀ i, |u i| < a) :
    StrictMono (Fin.cons (-a) (Fin.snoc u a) : Fin (m + 2) → ℝ) := by
  have h : StrictMono (Fin.snoc u a : Fin (m + 1) → ℝ) := fun i j hij => by
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.2 j.le_last)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using lt_of_le_of_lt (le_abs_self _) (hb i)
      | cast j => simpa using hu (Fin.castSucc_lt_castSucc_iff.1 hij)
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; linarith
      | cast j => simpa using (abs_lt.1 (hb j)).1
    | succ i => simpa using h (Fin.succ_lt_succ_iff.1 hij)

/-- Increasing places in `(-3/4, 3/4)` are taken at the lanes by a smooth increasing function that
fixes `±3/4` and takes the width of the cube into itself. -/
theorem exists_lanePlaces {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (hb : ∀ j, |x j| < 3 / 4) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ (∀ s, |s| = 3 / 4 → f s = s) ∧
      (∀ s, |s| < 1 → |f s| < 1) ∧ ∀ j, f (lane n j) = x j := by
  have hl : StrictMono (lane n) := fun i j h =>
    mul_lt_mul_of_pos_left (lanePlace_strictMono _ h) (by norm_num)
  have hlb : ∀ j, |lane n j| < 3 / 4 := fun j => (abs_lane_lt j).trans (by norm_num)
  let ends : (Fin n → ℝ) → Fin (n + 4) → ℝ := fun u =>
    Fin.cons (-1) (Fin.snoc (Fin.cons (-(3 / 4)) (Fin.snoc u (3 / 4))) 1)
  have hm : ∀ {u : Fin n → ℝ}, StrictMono u → (∀ j, |u j| < 3 / 4) → StrictMono (ends u) :=
    fun {u} hu hub => strictMono_cons_snoc (strictMono_cons_snoc hu (by norm_num) hub) one_pos
      fun i => by
        induction i using Fin.cases with
        | zero => norm_num
        | succ i =>
          induction i using Fin.lastCases with
          | last => norm_num
          | cast i => simpa using (hub i).trans (by norm_num)
  obtain ⟨f, hf, hf', hft⟩ := exists_increasing_through (n + 3) (ends (lane n)) (ends x)
    (hm hl hlb) (hm hx hb)
  have hlo : f (-1) = -1 := by simpa [ends] using hft 0
  have hhi : f 1 = 1 := by simpa [ends] using hft (Fin.succ (Fin.last (n + 2)))
  have hlq : f (-(3 / 4)) = -(3 / 4) := by
    simpa [ends] using hft (Fin.succ (Fin.castSucc 0))
  have hhq : f (3 / 4) = 3 / 4 := by
    simpa [ends] using hft (Fin.succ (Fin.castSucc (Fin.succ (Fin.last n))))
  refine ⟨f, hf, hf', fun s hs => ?_, fun s hs => ?_, fun j => ?_⟩
  · rcases (abs_eq (by norm_num)).1 hs with rfl | rfl
    exacts [hhq, hlq]
  · obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have hm' := strictMono_of_deriv_pos hf'
    exact abs_lt.2 ⟨hlo ▸ hm' h1, hhi ▸ hm' h2⟩
  · simpa only [ends, Fin.cons_succ, Fin.snoc_castSucc] using
      hft (Fin.succ (Fin.castSucc (Fin.succ (Fin.castSucc j))))

end CubeCircle

variable {r : ℕ} [r.AtLeastTwo]

open CubeCircle

/-- The ribbons of the leaned circle moved in the width are the moved ribbons of the circle of the
drawing. -/
lemma ribbons_warpLink_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ s, 0 < deriv g s)
    (U : UnrolledWeightModule r) :
    (RibbonPicture.ofGraph
      ((warpLink hg hg' 1 ⟨zero_le_one, le_rfl⟩).toFramedLink.toRibbonGraph
        (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1).ribbons =
      RibbonPicture.strandRibbon
        (fun t => tangentMap (𝓡 3) (𝓡 3) (widthMap g) (circleBand true chartField t))
        (Icc 0 1) U := by
  set T := ((warpLink hg hg' 1 ⟨zero_le_one, le_rfl⟩).toFramedLink.toRibbonGraph
    (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1
  set b := fun t => tangentMap (𝓡 3) (𝓡 3) (widthMap g) (circleBand true chartField t)
  have hb : ∀ i, T.band (.inl i) = b := fun i => funext fun t => by
    show framedPoint (widthMap g (leanCurve 1 t)) (warpField g 1 t) = _
    refine Bundle.TotalSpace.ext (by
      show widthMap g (leanCurve 1 t) = widthMap g (circlePoint true t)
      rw [leanCurve_one]) (heq_of_eq (PiLp.ext fun k => ?_))
    obtain ⟨e0, e1, e2⟩ := coord_tangentMap_widthMap hg (circleBand true chartField t)
    have hw : warpField g 1 t = !₂[deriv g (circlePoint true t 0) * chartField t 0, chartField t 1,
        chartField t 2] := by rw [warpField, leanField_one, leanCurve_one]
    show warpField g 1 t k = _
    rw [hw]
    fin_cases k
    exacts [e0.symm, e1.symm, e2.symm]
  have key : ∀ i, RibbonPicture.strandRibbon (T.band (.inl i)) univ U =
      RibbonPicture.strandRibbon b (Icc 0 1) U := fun i => by
    rw [← hb i]
    exact framedPoints_univ (c := U) ⟨T.contMDiffOn_band (Sum.inl i),
      fun t _ => T.linearIndependent_band (Sum.inl i) (mem_univ t)⟩
      (T.isFramedLinkBand.periodic i)
  rw [RibbonPicture.ribbons_ofGraph]
  refine Subset.antisymm (iUnion_subset ?_) ((key ⟨0, Nat.one_pos⟩).symm.subset.trans
    (subset_iUnion (fun e => RibbonPicture.strandRibbon (T.band e) (T.domain e)
      (T.strandColour e)) (.inl ⟨0, Nat.one_pos⟩)))
  rintro (i | i)
  exacts [(key i).subset, i.elim0]

namespace SpaceRibbonGraph

/-- **The circle round a row.** A flat circle of framing number zero round a straight row deforms
off the graph into the circle of the drawing of the encircling. -/
theorem exists_encircled_row (R : SpaceRibbonGraph r)
    {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
    (hrow : IsStraightRow (RibbonPicture.ofGraph R.1) t x (-1) 1) (hx : ∀ j, |x j| < 3 / 4)
    (C : SpatialFramedLink) (hC : C.numComponents = 1)
    (hcurve : ∀ i u, C.curve i u =
      !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))])
    (hf₀ : ∀ i, C.framingNumber i = 0) (U : UnrolledWeightModule r)
    (hd : Disjoint C.toFramedLink.image R.1.image) :
    ∃ S : SpaceRibbonGraph r, (R.withLoops C.toFramedLink (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling true t U) := by
  obtain ⟨L, v, hv⟩ := C
  obtain ⟨n, γ, hγs, hγp, hγd, hγe⟩ := L
  obtain rfl : n = 1 := hC
  set h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨f, hf, hf', hfix, hbox', hplace⟩ := exists_lanePlaces hrow.strictMono hx
  set g : ℝ → ℝ → ℝ := fun w s => (1 - w) * s + w * f s with hgdef
  have hgs : ∀ w, ContDiff ℝ ∞ (g w) := fun w =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hf)
  have hgd : ∀ w s, deriv (g w) s = (1 - w) + w * deriv f s := fun w s =>
    (((hasDerivAt_id' s).const_mul (1 - w)).add
      ((hf.differentiable (by simp) s).hasDerivAt.const_mul w) |>.congr_deriv (by ring)).deriv
  have hg' : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s, 0 < deriv (g w) s := fun w hw s => by
    rw [hgd]
    rcases hw.1.eq_or_lt with rfl | h
    · norm_num
    · nlinarith [hf' s, hw.2]
  let wL : ∀ w, w ∈ Icc (0 : ℝ) 1 → SpatialFramedLink := fun w hw =>
    warpLink (hgs w) (hg' w hw) w hw
  have hg0 : g 0 = id := funext fun s => by simp [g]
  have hoff : ∀ w ∈ Icc (0 : ℝ) 1, ∀ u, widthMap (g w) (leanCurve w u) ∉ R.1.image :=
    fun w hw u hm => by
    rw [← RibbonPicture.points_ofGraph] at hm
    obtain ⟨hbox, h2⟩ := leanCurve_mem hw u
    have h0 : |g w (leanCurve w u 0)| ≤ 1 := by
      obtain ⟨a, b⟩ := abs_lt.1 (hbox 0)
      obtain ⟨a', b'⟩ := abs_lt.1 (hbox' _ (hbox 0))
      rw [abs_le]
      simp only [g]
      constructor <;> nlinarith [hw.1, hw.2]
    have hcol : widthMap (g w) (leanCurve w u) ∈ columnBox (-1) 1 :=
      ⟨h0, (hbox 2).le, abs_le.1 (hbox 1).le⟩
    rcases hm with hm | hm
    · obtain ⟨j, hj⟩ := hrow.exists_place hm hcol
      have e0 := congrArg (fun z : Space => z 0) hj
      have e2 := congrArg (fun z : Space => z 2) hj
      simp [widthMap] at e0 e2
      have h34 := h2 e2
      simp only [g, hfix _ h34] at e0
      rw [show leanCurve w u 0 = x j by linarith] at h34
      linarith [hx j]
    · obtain ⟨c, hc, p, hp⟩ := mem_iUnion₂.1 hm
      exact hrow.coupons.subset ⟨hc, p, hp.symm ▸ hcol⟩
  have hdisj : ∀ w (hw : w ∈ Icc (0 : ℝ) 1),
      Disjoint (wL w hw).toFramedLink.image R.1.image := fun w hw => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
    exact hoff w hw u
  have hw0 : widthMap (g 0) = id := funext fun z => PiLp.ext fun k => by
    fin_cases k <;> simp [widthMap, hg0]
  obtain rfl : γ = fun _ u => widthMap (g 0) (leanCurve 0 u) := funext fun i => funext fun u =>
    (hcurve i u).trans (by rw [hw0]; ext k; fin_cases k <;> simp [leanCurve])
  have hfr : ∀ i, (wL 0 h0).framingNumber i = 0 := fun i =>
    (SpatialFramedLink.framingNumber_eq_of_curve_eq (F' := leanLink 0 h0) (j := i)
      (fun u => congrFun hw0 _) fun u => PiLp.ext fun k => by
        fin_cases k <;> simp [wL, warpLink, warpField, leanLink, hgd]).trans
      (framingNumber_leanLink_zero i)
  have i1 := R.withLoops_isIsotopic_of_framings ⟨(wL 0 h0).toLink, v, hv⟩
    (fun i => (wL 0 h0).framing i) (wL 0 h0).isFraming
    (fun i => SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq
      (L := (wL 0 h0).toLink) hv (wL 0 h0).isFraming i ((hf₀ i).trans (hfr i).symm))
    (fun _ => U) hd (hdisj 0 h0)
  set σ := smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := smoothTransition.contDiff.comp contDiff_fst
  have i2 := R.withLoops_isIsotopic_of_family (L := (wL 0 h0).toFramedLink)
    (L' := (wL 1 h1).toFramedLink)
    (fun _ p => framedPoint (widthMap (g (σ p.1)) (leanCurve (σ p.1) p.2))
      (warpField (g (σ p.1)) (σ p.1) p.2)) (Equiv.refl _)
    (fun _ => ?_) (fun s => (wL (σ s) (hσ s)).toFramedLink.isFramedLinkBand)
    (fun i u => by simp [σ]; rfl) (fun i u => by simp [σ]; rfl)
    (fun s i u => hoff _ (hσ s) u) (fun _ => U) (hdisj 0 h0) (hdisj 1 h1)
  swap
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => leanCurve (σ p.1) p.2 :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [leanCurve] <;> fun_prop
    have hf₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => leanField (σ p.1) p.2 :=
      ((contDiff_const.sub hσs).smul (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp <;> fun_prop)).add
        (hσs.smul ((isPlanarFraming_chartField true).smooth.comp contDiff_snd))
    have hc0 := contDiff_euclidean.1 hc 0
    have hc' : ContDiff ℝ ∞ fun p : ℝ × ℝ => widthMap (g (σ p.1)) (leanCurve (σ p.1) p.2) :=
      contDiff_euclidean.2 fun i => by
        fin_cases i
        exacts [((contDiff_const.sub hσs).mul hc0).add (hσs.mul (hf.comp hc0)),
          contDiff_euclidean.1 hc 1, contDiff_euclidean.1 hc 2]
    have hf₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => warpField (g (σ p.1)) (σ p.1) p.2 :=
      contDiff_euclidean.2 fun i => by
        fin_cases i
        · simp only [warpField, hgd]
          exact ((contDiff_const.sub hσs).add
            (hσs.mul ((contDiff_infty_iff_deriv.1 hf).2.comp hc0))).mul
              (contDiff_euclidean.1 hf₀ 0)
        exacts [contDiff_euclidean.1 hf₀ 1, contDiff_euclidean.1 hf₀ 2]
    have h := hc'.contMDiff.prodMk hf₁.contMDiff
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp h
  refine ⟨R.withLoops (wL 1 h1).toFramedLink (fun _ => U) (hdisj 1 h1),
    Relation.EqvGen.trans _ _ _ i1 i2, ?_, ?_⟩
  all_goals
    set S := R.withLoops (wL 1 h1).toFramedLink (fun _ => U) (hdisj 1 h1)
    set P := RibbonPicture.ofGraph ((wL 1 h1).toFramedLink.toRibbonGraph
      (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1 with hPdef
    have hS : RibbonPicture.ofGraph S.1 = P.union (RibbonPicture.ofGraph R.1) :=
      RibbonPicture.ofGraph_union _ R.1
        ((hdisj 1 h1).mono_left (FramedLink.image_toRibbonGraph _ _).le)
    have hPc : P.coupons = ∅ := subset_empty_iff.1 fun _ ⟨c, _⟩ => c.elim0
    have hPr : P.ribbons = RibbonPicture.strandRibbon
        (fun t => tangentMap (𝓡 3) (𝓡 3) (widthMap (g 1)) (circleBand true chartField t))
        (Icc 0 1) U :=
      ribbons_warpLink_one (hgs 1) (hg' 1 h1) U
    have hPm : ∀ d ∈ P.ribbons, d.framed.proj ∈ modelBox := fun d hd => by
      rw [hPr] at hd
      obtain ⟨u, -, q, -, rfl⟩ := hd
      have hm := circlePoint_mem_modelBox true u
      intro k
      fin_cases k
      exacts [show |g 1 (circlePoint true u 0)| < 1 by simpa [g] using hbox' _ (hm 0), hm 1, hm 2]
    rw [hS, RibbonPicture.restrict_union]
  · refine Prod.ext (union_eq_right.2 ?_) (union_eq_right.2 ?_)
    · exact fun d hd => absurd (hPm d hd.1) hd.2
    · exact fun c hc => absurd hc.1 (by rw [hPc]; exact notMem_empty c)
  set A := (RibbonPicture.ofGraph R.1).restrict closedBox
  have hP' : (P.restrict closedBox).ribbons = P.ribbons :=
    Set.ext fun d => ⟨fun hd => hd.1, fun hd => ⟨hd, fun i => (hPm d hd i).le⟩⟩
  have hA : A = (RibbonPicture.ofGraph R.1).restrict (columnBox (-1) 1) := by
    simp only [A, closedBox_eq_columnBox]
  have hg1 : g 1 = f := funext fun s => by simp [g]
  rw [hg1] at hPr
  set W := widthMap f
  set D : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    picture true t (fun _ => 1) chartField U
  have hDbase : ∀ d ∈ D.ribbons, d.direction.proj = d.framed.proj := by
    rintro d (hd' | ⟨u, hu, q, hq, rfl⟩)
    · obtain ⟨j, u, hu, q, hq, rfl⟩ := mem_iUnion.1 hd'
      rfl
    · rfl
  have hcirc : (P.restrict closedBox).ribbons =
      ((RibbonPicture.map W ((RibbonPicture.strandRibbon (circleBand true chartField) (Icc 0 1) U,
        ∅) : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))) :
          SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).ribbons :=
    by
      rw [hP', hPr]
      exact (RibbonPicture.image_strandRibbon (contMDiff_widthMap hf)
        ((RibbonExamples.contMDiff_framedPoint (contDiff_circlePoint true)
          (isPlanarFraming_chartField true).smooth).contMDiffOn) U).symm
  have hlines : ∀ q, (∃ j, ∃ y ∈ Icc (-1 : ℝ) 1, ∃ p : ℝ, 0 < p ∧
      q = ((!₂[x j, y, 0] : Space),
        (⟨!₂[x j, y, 0], p • !₂[0, rowSign (t.get j), 0]⟩ : TangentBundle (𝓡 3) Space),
        (t.get j).1)) ↔
      q ∈ ((linesPicture t : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).map W).cores := by
    intro q
    have key : ∀ j y (p : ℝ), tangentMap (𝓡 3) (𝓡 3) W
        (⟨!₂[lane t.length j, y, 0], p • !₂[0, rowSign (t.get j), 0]⟩ :
          TangentBundle (𝓡 3) Space) = ⟨!₂[x j, y, 0], p • !₂[0, rowSign (t.get j), 0]⟩ := by
      intro j y p
      set v : TangentBundle (𝓡 3) Space :=
        ⟨!₂[lane t.length j, y, 0], p • !₂[0, rowSign (t.get j), 0]⟩
      obtain ⟨e0, e1, e2⟩ := coord_tangentMap_widthMap hf v
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq (PiLp.ext fun k => ?_))
      · show widthMap f !₂[lane t.length j, y, 0] = _
        ext k
        fin_cases k <;> simp [widthMap, hplace]
      · fin_cases k
        · exact e0.trans (by simp [v, coord])
        exacts [e1, e2]
    constructor
    · rintro ⟨j, y, hy, p, hp, rfl⟩
      refine ⟨_, ⟨_, mem_linesPicture_iff.2 ⟨j, y, p, abs_le.2 hy, hp, rfl⟩, rfl⟩, ?_⟩
      exact Prod.ext (congrArg Bundle.TotalSpace.proj (key j y p)) (Prod.ext (key j y p) rfl)
    · rintro ⟨_, ⟨d, hd', rfl⟩, rfl⟩
      obtain ⟨j, y, p, hy, hp, rfl⟩ := mem_linesPicture_iff.1 hd'
      exact ⟨j, y, abs_le.1 hy, p, hp,
        Prod.ext (congrArg Bundle.TotalSpace.proj (key j y p)) (Prod.ext (key j y p) rfl)⟩
  have hcores : (D.map W : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).cores = ((P.restrict closedBox).union A).cores := by
    show _ '' (_ '' (_ ∪ _)) = _ '' (_ ∪ _)
    rw [image_union, image_union, image_union, union_comm, hcirc]
    refine congrArg _ ?_
    show ((linesPicture t : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).map W).cores = A.cores
    rw [hA, hrow.cores_eq]
    exact Set.ext fun q => (hlines q).symm
  have hcoup : ((P.restrict closedBox).union A).coupons = ∅ := by
    show _ ∪ _ = ∅
    rw [hA, hrow.coupons, union_empty]
    exact subset_empty_iff.1 fun c hc => hPc ▸ hc.1
  have hD := (Encircled.isDrawing (o := true) (s := t) (f := fun _ => 1) (δ := U)
    (Coupon := CouponColour (UnrolledWeightModule r))
    (fun _ => one_pos) (isPlanarFraming_chartField true)).map_widthMap hf' hf hDbase rfl hbox'
  refine hD.of_cores_eq hcores ((image_empty _).trans hcoup.symm) ?_ ?_
  · rintro d (hd' | hd')
    · obtain ⟨d₀, hd₀, rfl⟩ := hcirc.subset hd'
      obtain ⟨i, y, -, -, ⟨hl2, hl⟩, -⟩ := exists_strand_of_mem (s := t) (f := fun _ => 1)
        (fun _ => one_pos) (isPlanarFraming_chartField true) (δ := U)
        (Coupon := CouponColour (UnrolledWeightModule r)) (d := d₀)
        (.inr hd₀)
      obtain ⟨f0, f1, f2⟩ := coord_tangentMap_widthMap hf d₀.framed
      obtain ⟨v0, v1, -⟩ := coord_tangentMap_widthMap hf d₀.direction
      refine ⟨f2.trans hl2, ?_⟩
      show 0 < coord 0 (tangentMap (𝓡 3) (𝓡 3) W d₀.direction) *
          coord 1 (tangentMap (𝓡 3) (𝓡 3) W d₀.framed) -
        coord 1 (tangentMap (𝓡 3) (𝓡 3) W d₀.direction) *
          coord 0 (tangentMap (𝓡 3) (𝓡 3) W d₀.framed)
      rw [f0, f1, v0, v1, hDbase _ (.inr hd₀)]
      nlinarith [mul_pos (hf' (d₀.framed.proj 0)) hl]
    · rw [hA] at hd'
      obtain ⟨j, -, -, hl, -⟩ := hrow.straight d hd'.1 hd'.2
      exact hl
  · refine RibbonPicture.IsOfArcs.union_of_subset (T := S.1) ?_ ?_ ?_ ?_
    · refine (((Encircled.isDrawing (o := true) (s := []) (f := fun _ => 1) (δ := U)
        (Coupon := CouponColour (UnrolledWeightModule r))
        (fun _ => one_pos) (isPlanarFraming_chartField true)).2.2).map (contMDiff_widthMap hf)
          (widthMap_injective hf')).of_ribbons_eq ?_
      rw [hcirc]
      show _ '' ((⋃ j : Fin 0, _) ∪ _) = _
      rw [iUnion_of_empty, empty_union]
      rfl
    · rw [hA]
      exact hrow.isOfArcs (by norm_num)
    · exact fun d hd' => hS ▸ .inl hd'.1
    · exact fun d hd' => hS ▸ .inr hd'.1

end SpaceRibbonGraph

end Canon

end
