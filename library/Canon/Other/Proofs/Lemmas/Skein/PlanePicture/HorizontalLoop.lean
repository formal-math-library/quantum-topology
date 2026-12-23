import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.MovingLoop
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# Horizontal loops about a vertical axis

A circle in a horizontal plane may be flattened on its right side until it runs straight there,
and its framing may lean from the vertical to the outward radial vector; all stages are framed
loops. A horizontal circle may also be turned about its diameter into the picture plane, where its
vertical framing becomes the normal of the picture.

## Main definitions

* `Canon.Skein.PlanePicture.levelLoop`, `Canon.Skein.PlanePicture.levelFrame`: horizontal loops;
* `Canon.Skein.PlanePicture.turnedLoop`, `Canon.Skein.PlanePicture.turnedFrame`: turned circles.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity
open Closure (sn cn contDiff_sn contDiff_cn sn_add_one cn_add_one hasDerivAt_sn hasDerivAt_cn)

/-- The abscissa on the unit circle with its right side flattened by the amount `σ`. -/
def flattened (σ c : ℝ) : ℝ := c + σ * smoothTransition (4 * c - 2) * (1 - c)

lemma contDiff_flattened : ContDiff ℝ ∞ fun p : ℝ × ℝ => flattened p.1 p.2 :=
  contDiff_snd.add ((contDiff_fst.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_snd).sub contDiff_const))).mul (contDiff_const.sub contDiff_snd))

@[simp] lemma flattened_zero (c : ℝ) : flattened 0 c = c := by simp [flattened]

lemma flattened_of_le (σ : ℝ) {c : ℝ} (h : c ≤ 1 / 2) : flattened σ c = c := by
  rw [flattened, smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma flattened_one_of_le {c : ℝ} (h : 3 / 4 ≤ c) : flattened 1 c = 1 := by
  rw [flattened, smoothTransition.one_of_one_le (by linarith)]
  ring

lemma le_flattened {σ c : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hc : c ≤ 1) :
    c ≤ flattened σ c ∧ flattened σ c ≤ 1 := by
  have h0 := smoothTransition.nonneg (4 * c - 2)
  have h1 := smoothTransition.le_one (4 * c - 2)
  have h2 : σ * smoothTransition (4 * c - 2) ≤ 1 := mul_le_one₀ hσ.2 h0 h1
  rw [flattened]
  constructor <;> nlinarith [mul_nonneg hσ.1 h0]

lemma hasDerivAt_flattened (σ c : ℝ) : HasDerivAt (flattened σ)
    (1 - σ * smoothTransition (4 * c - 2) +
      σ * (deriv smoothTransition (4 * c - 2) * 4) * (1 - c)) c := by
  have h := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (4 * c - 2)).hasDerivAt.comp c (((hasDerivAt_id c).const_mul 4).sub_const 2)
  refine ((hasDerivAt_id c).add ((h.const_mul σ).mul ((hasDerivAt_id c).const_sub 1))).congr_deriv
      ?_
  simp
  ring

lemma cn_le_one (t : ℝ) : cn t ≤ 1 := cos_le_one _

/-- The horizontal loop with centre `c` on the axis, radius `ρ`, height `h` and right side
flattened by `σ`. -/
def levelLoop (c ρ h σ t : ℝ) : E3 := !₂[c + ρ * flattened σ (cn t), ρ * sn t, h]

/-- The framing that leans from the vertical to the outward radius by the amount `l`. -/
def levelFrame (l t : ℝ) : E3 := !₂[l * cn t, l * sn t, 1 - l]

lemma contDiff_levelLoop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c ρ h σ t : X → ℝ} (hc : ContDiff ℝ ∞ c) (hρ : ContDiff ℝ ∞ ρ) (hh : ContDiff ℝ ∞ h)
    (hσ : ContDiff ℝ ∞ σ) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun q => levelLoop (c q) (ρ q) (h q) (σ q) (t q) := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [levelLoop]
  · exact hc.add (hρ.mul (contDiff_flattened.comp (hσ.prodMk (contDiff_cn.comp ht))))
  · exact hρ.mul (contDiff_sn.comp ht)
  · exact hh

lemma contDiff_levelFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l t : X → ℝ}
    (hl : ContDiff ℝ ∞ l) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun q => levelFrame (l q) (t q) := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [levelFrame]
  · exact hl.mul (contDiff_cn.comp ht)
  · exact hl.mul (contDiff_sn.comp ht)
  · exact contDiff_const.sub hl

lemma flattened_injective_of_sn_eq {σ s t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : sn s = sn t)
    (h : flattened σ (cn s) = flattened σ (cn t)) : cn s = cn t := by
  have hsq : cn s ^ 2 = cn t ^ 2 := by
    have := Closure.sn_sq_add_cn_sq s
    have := Closure.sn_sq_add_cn_sq t
    rw [hs] at *
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · exact e
  rcases le_or_gt (cn t) 0 with hc | hc
  · rw [flattened_of_le σ (show cn t ≤ 1 / 2 by linarith)] at h
    linarith [(le_flattened hσ (cn_le_one s)).1]
  · rw [flattened_of_le σ (show cn s ≤ 1 / 2 by linarith)] at h
    linarith [(le_flattened hσ (cn_le_one t)).1]

/-- **Horizontal loops are framed loops.** -/
theorem isFramedLoop_level (c h : ℝ) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ ∈ Icc (0 : ℝ) 1) {l : ℝ} :
    IsFramedLoop (levelLoop c ρ h σ) (levelFrame l) := by
  refine ⟨contDiff_levelLoop contDiff_const contDiff_const contDiff_const contDiff_const
      contDiff_id,
    contDiff_levelFrame contDiff_const contDiff_id,
    fun t => by simp [levelLoop, sn_add_one, cn_add_one],
    fun t => by simp [levelFrame, sn_add_one, cn_add_one], fun s t e => ?_, fun t => ?_⟩
  · have h0 := congrArg (fun p : E3 => p 0) e
    have h1 := congrArg (fun p : E3 => p 1) e
    simp [levelLoop, hρ.ne'] at h0 h1
    exact Closure.exists_eq_add_int h1 (flattened_injective_of_sn_eq hσ h1 h0)
  · set D := 1 - σ * smoothTransition (4 * cn t - 2) +
      σ * (deriv smoothTransition (4 * cn t - 2) * 4) * (1 - cn t) with hD
    have hd : HasDerivAt (levelLoop c ρ h σ)
        !₂[ρ * (D * -(2 * π * sn t)), ρ * (2 * π * cn t), 0] t := by
      refine LineKink.hasDerivAt_of_coords fun k => ?_
      fin_cases k <;> simp [levelLoop]
      · refine (((hasDerivAt_flattened σ (cn t)).comp t (hasDerivAt_cn t)).const_mul ρ).congr_deriv
            ?_
        simp [hD]
      · exact (hasDerivAt_sn t).const_mul ρ
      · exact hasDerivAt_const t h
    have hD0 : 0 ≤ D := by
      have h0 : 0 ≤ deriv smoothTransition (4 * cn t - 2) := smoothTransition.monotone.deriv_nonneg
      have h1 : σ * smoothTransition (4 * cn t - 2) ≤ 1 :=
        mul_le_one₀ hσ.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)
      have h2 := mul_nonneg (mul_nonneg hσ.1 (mul_nonneg h0 (by norm_num : (0 : ℝ) ≤ 4)))
        (sub_nonneg.2 (cn_le_one t))
      rw [hD]
      linarith
    have hpos : 0 < D * sn t ^ 2 + cn t ^ 2 := by
      rcases eq_or_ne (cn t) 0 with hc | hc
      · have hs : sn t ^ 2 = 1 := by have := Closure.sn_sq_add_cn_sq t; rw [hc] at this; linarith
        have hD1 : D = 1 := by
          have hdz : deriv smoothTransition (4 * cn t - 2) = 0 := by
            refine (Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)) ?_).trans
                (deriv_const _ _)
            filter_upwards [Iio_mem_nhds (show 4 * cn t - 2 < 0 by rw [hc]; norm_num)] with y hy
            exact smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [hD, hdz, smoothTransition.zero_of_nonpos (by rw [hc]; norm_num)]
          ring
        rw [hD1, hc, hs]
        norm_num
      · positivity
    rw [hd.deriv]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e0 := congrArg (fun p : E3 => p 0) hab
    have e1 := congrArg (fun p : E3 => p 1) hab
    have e2 := congrArg (fun p : E3 => p 2) hab
    simp [levelFrame] at e0 e1 e2
    have ha : a * (ρ * (2 * π) * (D * sn t ^ 2 + cn t ^ 2)) = 0 := by
      linear_combination cn t * e1 - sn t * e0
    have hp : 0 < ρ * (2 * π) * (D * sn t ^ 2 + cn t ^ 2) := by positivity
    obtain rfl : a = 0 := (mul_eq_zero.1 ha).resolve_right hp.ne'
    refine ⟨rfl, ?_⟩
    rcases e2 with hb | hl
    · exact hb
    · obtain rfl : l = 1 := by linarith
      have := Closure.sn_sq_add_cn_sq t
      simp at e0 e1
      rcases e0 with hb | hc
      · exact hb
      rcases e1 with hb | hs
      · exact hb
      simp [hc, hs] at this

/-- The horizontal circle turned about its diameter on the axis by the angle `α`. -/
def turnedLoop (c ρ h α t : ℝ) : E3 :=
  !₂[c + ρ * cn t, ρ * sn t * cos α, h - ρ * sn t * sin α]

/-- The vertical vector turned by the angle `α`. -/
def turnedFrame (α : ℝ) : E3 := !₂[0, sin α, cos α]

lemma contDiff_turnedLoop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c ρ h α t : X → ℝ} (hc : ContDiff ℝ ∞ c) (hρ : ContDiff ℝ ∞ ρ) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ α) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun q => turnedLoop (c q) (ρ q) (h q) (α q) (t q) := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [turnedLoop]
  · exact hc.add (hρ.mul (contDiff_cn.comp ht))
  · exact (hρ.mul (contDiff_sn.comp ht)).mul hα.cos
  · exact hh.sub ((hρ.mul (contDiff_sn.comp ht)).mul hα.sin)

lemma contDiff_turnedFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {α : X → ℝ}
    (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ fun q => turnedFrame (α q) := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [turnedFrame]
  · exact contDiff_const
  · exact hα.sin
  · exact hα.cos

/-- **Turned circles are framed loops.** -/
theorem isFramedLoop_turned (c h α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsFramedLoop (turnedLoop c ρ h α) fun _ => turnedFrame α := by
  have hsc := sin_sq_add_cos_sq α
  refine ⟨contDiff_turnedLoop contDiff_const contDiff_const contDiff_const contDiff_const
      contDiff_id,
    contDiff_const, fun t => by simp [turnedLoop, sn_add_one, cn_add_one], fun _ => rfl,
    fun s t e => ?_, fun t => ?_⟩
  · have h0 := congrArg (fun p : E3 => p 0) e
    have h1 := congrArg (fun p : E3 => p 1) e
    have h2 := congrArg (fun p : E3 => p 2) e
    simp [turnedLoop, hρ.ne'] at h0 h1 h2
    refine Closure.exists_eq_add_int ?_ h0
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    exacts [h1, h1, h2, absurd hsc (by rw [h1, h2]; norm_num)]
  · have hd : HasDerivAt (turnedLoop c ρ h α) !₂[ρ * -(2 * π * sn t),
        ρ * (2 * π * cn t) * cos α, -(ρ * (2 * π * cn t) * sin α)] t := by
      refine LineKink.hasDerivAt_of_coords fun k => ?_
      fin_cases k <;> simp [turnedLoop]
      · simpa using ((hasDerivAt_cn t).const_mul ρ).const_add c
      · exact ((hasDerivAt_sn t).const_mul ρ).mul_const _
      · simpa using (((hasDerivAt_sn t).const_mul ρ).mul_const _).const_sub h
    rw [hd.deriv]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e0 := congrArg (fun p : E3 => p 0) hab
    have e1 := congrArg (fun p : E3 => p 1) hab
    have e2 := congrArg (fun p : E3 => p 2) hab
    simp [turnedFrame, hρ.ne'] at e0 e1 e2
    have hb : b = 0 := by linear_combination sin α * e1 + cos α * e2 - b * hsc
    refine ⟨?_, hb⟩
    have ha : a * cn t = 0 := by
      have : a * (ρ * (2 * π)) * cn t = 0 := by
        linear_combination cos α * e1 - sin α * e2 - a * (ρ * (2 * π)) * cn t * hsc
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun h => (mul_eq_zero.1 h).resolve_right
        (by positivity))
    by_contra hne
    have hc := (mul_eq_zero.1 ha).resolve_left hne
    have hs : sn t = 0 := by simpa [hne, pi_ne_zero] using e0
    simpa [hc, hs] using Closure.sn_sq_add_cn_sq t

lemma turnedLoop_zero (c ρ h : ℝ) :
    turnedLoop c ρ h 0 = levelLoop c ρ h 0 ∧ (fun _ : ℝ => turnedFrame 0) = levelFrame 0 :=
  ⟨funext fun t => by simp [turnedLoop, levelLoop],
    funext fun t => by simp [turnedFrame, levelFrame]⟩

/-- A quarter turn brings the circle into the picture. -/
lemma turnedLoop_pi_div_two (c ρ h t : ℝ) :
    turnedLoop c ρ h (π / 2) t = spacePoint ⟨c + ρ * cn t, h - ρ * sn t⟩ ∧
      turnedFrame (π / 2) = normal := by
  constructor <;> ext k <;> fin_cases k <;> simp [turnedLoop, turnedFrame, spacePoint, normal]

end Canon.Skein.PlanePicture

end
