import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Skein.ModelBox
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# A closed crossing and its two closed smoothings

Three explicit links in space with vertical framing: a figure eight curve with one crossing, and
the two links that come from smoothing this crossing inside the modelBox `(-1,1)³`, namely two
circles and one circle. Each is given with a smooth family that turns it into round circles.
The coordinates `u = x - y` and `w = x + y` are used throughout.
-/

noncomputable section

open Real
open scoped Manifold ContDiff

namespace Canon.Skein.Closure

/-- The point with `x - y = u`, `x + y = w` and height `z`. -/
def pt (u w z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[(u + w) / 2, (w - u) / 2, z]

@[simp] lemma pt_zero (u w z : ℝ) : pt u w z 0 = (u + w) / 2 := rfl

@[simp] lemma pt_one (u w z : ℝ) : pt u w z 1 = (w - u) / 2 := rfl

@[simp] lemma pt_two (u w z : ℝ) : pt u w z 2 = z := rfl

lemma pt_eq_iff {u w z u' w' z' : ℝ} : pt u w z = pt u' w' z' ↔ u = u' ∧ w = w' ∧ z = z' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp at h0 h1 h2
  exact ⟨by linarith, by linarith, h2⟩

/-- A framed point with vertical framing. -/
def lift (p : EuclideanSpace ℝ (Fin 3)) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨p, EuclideanSpace.single 2 1⟩

/-- The curve with the given coordinates, framed vertically. -/
def vband (u w z : ℝ → ℝ) : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  fun t => lift (pt (u t) (w t) (z t))

lemma contMDiff_vband {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u w z : F → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    ContMDiff 𝓘(ℝ, F) (𝓡 3).tangent ∞ fun t => lift (pt (u t) (w t) (z t)) := by
  have hp : ContDiff ℝ ∞ fun t => pt (u t) (w t) (z t) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp <;> fun_prop
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hp.prodMk contDiff_const) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
        fun t => (pt (u t) (w t) (z t), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

lemma isFramedLinkBand_vband {n : ℕ} {u w z : Fin n → ℝ → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hper : ∀ i t, u i (t + 1) = u i t ∧ w i (t + 1) = w i t ∧ z i (t + 1) = z i t)
    (hinj : ∀ i j s t, u i s = u j t → w i s = w j t → z i s = z j t →
      i = j ∧ ∃ k : ℤ, t = s + k)
    (hreg : ∀ i t, deriv (u i) t ≠ 0 ∨ deriv (w i) t ≠ 0) :
    IsFramedLinkBand fun i => vband (u i) (w i) (z i) := by
  refine ⟨fun i => contMDiff_vband (hu i) (hw i) (hz i),
    fun i t => by simp only [vband]; rw [(hper i t).1, (hper i t).2.1, (hper i t).2.2],
    fun i j s t h => ?_, fun i t => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := pt_eq_iff.1 h
    exact hinj i j s t h₁ h₂ h₃
  have hd : Differentiable ℝ fun s => pt (u i s) (w i s) (z i s) :=
    differentiable_euclidean.2 fun j => by
      have := (hu i).differentiable (by simp)
      have := (hw i).differentiable (by simp)
      have := (hz i).differentiable (by simp)
      fin_cases j <;> simp <;> fun_prop
  have hj : ∀ j : Fin 3, deriv (fun s => pt (u i s) (w i s) (z i s)) t j =
      deriv (fun s => pt (u i s) (w i s) (z i s) j) t := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (hd t).hasDerivAt).deriv.symm
  have h0 : deriv (fun s => pt (u i s) (w i s) (z i s)) t 0 =
      (deriv (u i) t + deriv (w i) t) / 2 := by
    rw [hj 0]
    exact ((((hu i).differentiable (by simp) t).hasDerivAt.add
      ((hw i).differentiable (by simp) t).hasDerivAt).div_const 2).deriv
  have h1 : deriv (fun s => pt (u i s) (w i s) (z i s)) t 1 =
      (deriv (w i) t - deriv (u i) t) / 2 := by
    rw [hj 1]
    exact ((((hw i).differentiable (by simp) t).hasDerivAt.sub
      ((hu i).differentiable (by simp) t).hasDerivAt).div_const 2).deriv
  have hv : curveVelocity (𝓡 3) (fun s => pt (u i s) (w i s) (z i s)) t =
      deriv (fun s => pt (u i s) (w i s) (z i s)) t := by
    rw [curveVelocity, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ)
      (f := fun s => pt (u i s) (w i s) (z i s)) (x := t)
  show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
    ![curveVelocity (𝓡 3) (fun s => pt (u i s) (w i s) (z i s)) t, EuclideanSpace.single 2 1]
  rw [hv, LinearIndependent.pair_iff]
  intro a b hab
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hab
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hab
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hab
  simp at e0 e1 e2
  have ha : a = 0 := by
    rcases e0 with e0 | e0
    · exact e0
    rcases e1 with e1 | e1
    · exact e1
    rw [h0] at e0
    rw [h1] at e1
    rcases hreg i t with h | h <;> exact absurd (by linarith) h
  exact ⟨ha, by simpa [ha] using e2⟩

/-! ### Two auxiliary functions of one variable -/

lemma lt_of_bend_ne_zero {s : ℝ} (h : bend s ≠ 0) : s < 1 / 4 := by
  by_contra hs
  exact h (by simp [bend, Real.smoothTransition.zero_of_nonpos (show 1 - 4 * s ≤ 0 by linarith)])

/-- The function that pushes the back of the curves out of the cube. -/
def push (q : ℝ) : ℝ := 128 / expNegInvGlue (1 / 4) * expNegInvGlue (q - 1 / 4)

lemma contDiff_push : ContDiff ℝ ∞ push := by unfold push; fun_prop

lemma push_nonneg (q : ℝ) : 0 ≤ push q :=
  mul_nonneg (div_nonneg (by norm_num) (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)

lemma push_eq_zero {q : ℝ} (h : q ≤ 1 / 4) : push q = 0 := by
  rw [push, expNegInvGlue.zero_of_nonpos (show q - 1 / 4 ≤ 0 by linarith), mul_zero]

lemma push_pos {q : ℝ} (h : 1 / 4 < q) : 0 < push q :=
  mul_pos (div_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)))
    (expNegInvGlue.pos_of_pos (by linarith))

lemma monotone_push : Monotone push := fun a b h => by
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (expNegInvGlue.nonneg _))
  rcases le_or_gt (a - 1 / 4) 0 with ha | ha
  · rw [expNegInvGlue.zero_of_nonpos ha]; exact expNegInvGlue.nonneg _
  · have hb : 0 < b - 1 / 4 := by linarith
    simp only [expNegInvGlue, if_neg (not_le.2 ha), if_neg (not_le.2 hb)]
    gcongr

lemma le_push {q : ℝ} (h : 1 / 2 ≤ q) : 128 ≤ push q := by
  refine le_trans ?_ (monotone_push h)
  rw [push, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
    div_mul_cancel₀ _ (expNegInvGlue.pos_of_pos (by norm_num)).ne']

/-- The square of the coordinate `u` of the figure eight, as a function of `sin²`. -/
def gsq (q : ℝ) : ℝ := q * (64 * (1 - q) + push q)

lemma le_gsq {q : ℝ} (h₀ : 0 ≤ q) : 64 * (q * (1 - q)) ≤ gsq q := by
  unfold gsq; nlinarith [push_nonneg q]

lemma gsq_of_le {q : ℝ} (h : q ≤ 1 / 4) : gsq q = 64 * (q * (1 - q)) := by
  rw [gsq, push_eq_zero h]; ring

lemma le_quarter_of_gsq_lt {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (h : gsq q < 7) : q ≤ 1 / 8 := by
  by_contra hq
  rcases le_or_gt q (1 / 2) with h2 | h2
  · nlinarith [le_gsq h₀]
  · unfold gsq at h; nlinarith [le_push h2.le]

lemma gsq_gap {q : ℝ} (h₀ : 0 ≤ q) (h : q < 1 / 2) : gsq q + 128 * (1 - 2 * q) ≤ gsq (1 - q) := by
  have h1 := le_push (show 1 / 2 ≤ 1 - q by linarith)
  have h2 := monotone_push (show q ≤ 1 - q by linarith)
  unfold gsq
  nlinarith [push_nonneg q]

lemma strictMonoOn_gsq : StrictMonoOn gsq (Set.Icc 0 1) := by
  intro a ha b hb hab
  have h2 := monotone_push hab.le
  unfold gsq
  rcases le_or_gt (a + b) 1 with h | h
  · rcases le_or_gt b (1 / 4) with hb' | hb'
    · rw [push_eq_zero hb', push_eq_zero (show a ≤ 1 / 4 by linarith)]
      nlinarith
    · nlinarith [push_pos hb', push_nonneg a, ha.1]
  · nlinarith [le_push (show 1 / 2 ≤ b by linarith), push_nonneg a, ha.1, hb.2]

/-! ### The coordinates along the three links -/

/-- The sine of the turn `2πt`. -/
def sn (t : ℝ) : ℝ := sin (2 * π * t)

/-- The cosine of the turn `2πt`. -/
def cn (t : ℝ) : ℝ := cos (2 * π * t)

lemma sn_sq_add_cn_sq (t : ℝ) : sn t ^ 2 + cn t ^ 2 = 1 := sin_sq_add_cos_sq _

lemma sn_add_one (t : ℝ) : sn (t + 1) = sn t := by simp [sn, mul_add, sin_add_two_pi]

lemma cn_add_one (t : ℝ) : cn (t + 1) = cn t := by simp [cn, mul_add, cos_add_two_pi]

lemma contDiff_sn : ContDiff ℝ ∞ sn := by unfold sn; fun_prop

lemma contDiff_cn : ContDiff ℝ ∞ cn := by unfold cn; fun_prop

lemma hasDerivAt_sn (t : ℝ) : HasDerivAt sn (2 * π * cn t) t := by
  have h := ((hasDerivAt_id t).const_mul (2 * π)).sin
  simp only [id_eq, mul_one] at h
  exact (mul_comm (2 * π) (cn t)).symm ▸ h

lemma hasDerivAt_cn (t : ℝ) : HasDerivAt cn (-(2 * π * sn t)) t := by
  have h := ((hasDerivAt_id t).const_mul (2 * π)).cos
  simp only [id_eq, mul_one] at h
  exact (show -sin (2 * π * t) * (2 * π) = -(2 * π * sn t) by rw [sn]; ring) ▸ h

lemma exists_eq_add_int {s t : ℝ} (hs : sn s = sn t) (hc : cn s = cn t) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨-k, mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
    (by push_cast; linear_combination -hk)⟩

lemma exists_sn_cn {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) : ∃ t, sn t = S ∧ cn t = C := by
  have hn : ‖(⟨C, S⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show C * C + S * S = 1 by linarith]
    simp
  refine ⟨Complex.arg ⟨C, S⟩ / (2 * π), ?_, ?_⟩
  · rw [sn, mul_div_cancel₀ _ (by positivity), Complex.sin_arg, hn, div_one]
  · rw [cn, mul_div_cancel₀ _ (by positivity), Complex.cos_arg (fun h0 => by simp [h0] at hn), hn,
      div_one]

lemma sn_sq_le_one (t : ℝ) : sn t ^ 2 ≤ 1 := by nlinarith [sn_sq_add_cn_sq t]

/-- The coordinate `u` shared by the figure eight and the single circle. -/
def ucoord (t : ℝ) : ℝ := sn t * √(64 * cn t ^ 2 + push (sn t ^ 2))

lemma ucoord_radicand_pos (t : ℝ) : 0 < 64 * cn t ^ 2 + push (sn t ^ 2) := by
  by_cases h : cn t = 0
  · have : sn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [h] at this; linarith
    rw [h, this]
    linarith [push_pos (show (1 : ℝ) / 4 < 1 by norm_num)]
  · nlinarith [push_nonneg (sn t ^ 2), sq_pos_of_ne_zero h]

lemma contDiff_ucoord : ContDiff ℝ ∞ ucoord :=
  contDiff_sn.mul <| ((contDiff_const.mul (contDiff_cn.pow 2)).add
    (contDiff_push.comp (contDiff_sn.pow 2))).sqrt fun t => (ucoord_radicand_pos t).ne'

lemma ucoord_add_one (t : ℝ) : ucoord (t + 1) = ucoord t := by
  simp [ucoord, sn_add_one, cn_add_one]

lemma ucoord_sq (t : ℝ) : ucoord t ^ 2 = gsq (sn t ^ 2) := by
  rw [ucoord, mul_pow, sq_sqrt (ucoord_radicand_pos t).le, gsq]
  linear_combination 64 * sn t ^ 2 * sn_sq_add_cn_sq t

lemma sn_eq_of_ucoord_eq {s t : ℝ} (h : ucoord s = ucoord t) : sn s = sn t := by
  have hq : sn s ^ 2 = sn t ^ 2 := strictMonoOn_gsq.injOn ⟨sq_nonneg _, sn_sq_le_one s⟩
    ⟨sq_nonneg _, sn_sq_le_one t⟩ (by rw [← ucoord_sq, ← ucoord_sq, h])
  have hc : cn s ^ 2 = cn t ^ 2 := by linarith [sn_sq_add_cn_sq s, sn_sq_add_cn_sq t]
  rw [ucoord, ucoord, hq, hc] at h
  exact mul_right_cancel₀ (sqrt_pos.2 (ucoord_radicand_pos t)).ne' h

/-- Along the curve `ucoord` increases exactly where the sine does. -/
lemma deriv_ucoord (t : ℝ) : ∃ a, 0 < a ∧ deriv ucoord t = 2 * π * cn t * a := by
  have hp : HasDerivAt push (deriv push (sn t ^ 2)) (sn t ^ 2) :=
    (contDiff_push.differentiable (by simp) _).hasDerivAt
  have hnn : 0 ≤ deriv push (sn t ^ 2) := monotone_push.deriv_nonneg
  have hG := ((((hasDerivAt_cn t).pow 2).const_mul 64).add
    (hp.comp t ((hasDerivAt_sn t).pow 2)))
  have hu : HasDerivAt ucoord _ t := (hasDerivAt_sn t).mul (hG.sqrt (ucoord_radicand_pos t).ne')
  have hsq := sq_sqrt (ucoord_radicand_pos t).le
  have hr := sqrt_pos.2 (ucoord_radicand_pos t)
  have hq1 := sn_sq_add_cn_sq t
  set r := √(64 * cn t ^ 2 + push (sn t ^ 2)) with hr'
  refine ⟨(64 * (1 - 2 * sn t ^ 2) + push (sn t ^ 2) + sn t ^ 2 * deriv push (sn t ^ 2)) / r,
    div_pos ?_ hr, ?_⟩
  · rcases lt_or_ge (sn t ^ 2) (1 / 2) with hq | hq
    · nlinarith [push_nonneg (sn t ^ 2), sq_nonneg (sn t)]
    · nlinarith [le_push hq]
  · rw [hu.deriv]
    simp only [Function.comp_apply, Pi.add_apply, Pi.pow_apply, ← hr']
    field_simp
    push_cast
    rw [hsq]
    linear_combination (128 : ℝ) * cn t * hq1

/-- The coordinate `w` of the figure eight. -/
def wcoord (t : ℝ) : ℝ := 8 * sn t * cn t

lemma contDiff_wcoord : ContDiff ℝ ∞ wcoord := by
  unfold wcoord; exact (contDiff_const.mul contDiff_sn).mul contDiff_cn

lemma wcoord_sq (t : ℝ) : wcoord t ^ 2 = 64 * (sn t ^ 2 * (1 - sn t ^ 2)) := by
  rw [wcoord]; linear_combination 64 * sn t ^ 2 * sn_sq_add_cn_sq t

/-- The height of the figure eight: the upper strand is raised over the origin. -/
def zcoord (t : ℝ) : ℝ := bend (wcoord t ^ 2) * Real.smoothTransition (4 * cn t - 2)

lemma contDiff_zcoord : ContDiff ℝ ∞ zcoord :=
  (contDiff_bend.comp (contDiff_wcoord.pow 2)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_cn).sub contDiff_const))

/-- The figure eight with one crossing, the upper strand along the first axis. -/
def kink : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := 1
  band _ := vband ucoord wcoord zcoord
  isFramedLinkBand := by
    refine isFramedLinkBand_vband (fun _ => contDiff_ucoord) (fun _ => contDiff_wcoord)
      (fun _ => contDiff_zcoord) (fun _ t => by
        simp [ucoord_add_one, wcoord, zcoord, sn_add_one, cn_add_one])
      (fun i j s t hu hw hz => ⟨Subsingleton.elim i j, ?_⟩) fun _ t => ?_
    · have hS := sn_eq_of_ucoord_eq hu
      refine exists_eq_add_int hS ?_
      by_cases h0 : sn s = 0
      · have hs := sn_sq_add_cn_sq s
        have ht := sn_sq_add_cn_sq t
        rw [← hS, h0] at ht
        rw [h0] at hs
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cn s ^ 2 = cn t ^ 2 by linarith) with h | h
        · exact h
        · exfalso
          rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by linarith) with h1 | h1 <;>
            · rw [h1] at h
              simp only [zcoord, wcoord, ← hS, h0, h, h1] at hz
              norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le,
                (bend_pos (show (0 : ℝ) < 1 / 4 by norm_num)).ne',
                  (bend_pos (show (0 : ℝ) < 1 / 4 by norm_num)).ne] at hz
      · simp only [wcoord, ← hS] at hw
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) h0) hw
    · obtain ⟨a, ha, hd⟩ := deriv_ucoord t
      by_cases h0 : cn t = 0
      · right
        have hw : HasDerivAt wcoord _ t :=
          ((hasDerivAt_sn t).const_mul 8).mul (hasDerivAt_cn t)
        rw [hw.deriv, h0]
        have : sn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [h0] at this; linarith
        intro h
        nlinarith [pi_pos]
      · left
        rw [hd]
        exact mul_ne_zero (mul_ne_zero (by positivity) h0) ha.ne'

/-- The factor of the cosine in the coordinate `w` of the single circle. -/
def mcoord (t : ℝ) : ℝ :=
  √(64 * sn t ^ 2 +
    4 * bend (ucoord t ^ 2) / (cn t ^ 2 + Real.smoothTransition (8 * sn t ^ 2 - 2)))

lemma mcoord_denominator_pos (t : ℝ) :
    0 < cn t ^ 2 + Real.smoothTransition (8 * sn t ^ 2 - 2) := by
  rcases lt_or_ge (sn t ^ 2) 1 with h | h
  · nlinarith [sn_sq_add_cn_sq t, Real.smoothTransition.nonneg (8 * sn t ^ 2 - 2)]
  · linarith [sq_nonneg (cn t),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * sn t ^ 2 - 2 by linarith)]

lemma mcoord_radicand_pos (t : ℝ) : 0 < 64 * sn t ^ 2 +
    4 * bend (ucoord t ^ 2) / (cn t ^ 2 + Real.smoothTransition (8 * sn t ^ 2 - 2)) := by
  by_cases h : sn t = 0
  · refine add_pos_of_nonneg_of_pos (by positivity) (div_pos (mul_pos (by norm_num)
      (bend_pos ?_)) (mcoord_denominator_pos t))
    simp [ucoord, h]
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by norm_num) (bend_nonneg _)) (mcoord_denominator_pos t).le)

lemma contDiff_mcoord : ContDiff ℝ ∞ mcoord :=
  ((contDiff_const.mul (contDiff_sn.pow 2)).add <|
    (contDiff_const.mul (contDiff_bend.comp (contDiff_ucoord.pow 2))).div
      ((contDiff_cn.pow 2).add (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_sn.pow 2)).sub contDiff_const)))
      fun t => (mcoord_denominator_pos t).ne').sqrt fun t => (mcoord_radicand_pos t).ne'

lemma mcoord_pos (t : ℝ) : 0 < mcoord t := sqrt_pos.2 (mcoord_radicand_pos t)

lemma cn_mul_mcoord_sq (t : ℝ) : (cn t * mcoord t) ^ 2 =
    64 * (sn t ^ 2 * (1 - sn t ^ 2)) + 4 * bend (ucoord t ^ 2) := by
  rw [mcoord, mul_pow, sq_sqrt (mcoord_radicand_pos t).le]
  have h1 := sn_sq_add_cn_sq t
  by_cases hb : bend (ucoord t ^ 2) = 0
  · rw [hb, show cn t ^ 2 = 1 - sn t ^ 2 by linarith]; ring
  · have h8 := le_quarter_of_gsq_lt (sq_nonneg (sn t)) (sn_sq_le_one t)
      (by rw [← ucoord_sq]; linarith [lt_of_bend_ne_zero hb])
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    have hc : cn t ^ 2 ≠ 0 := by nlinarith
    have hc' : cn t ^ 2 = 1 - sn t ^ 2 := by linarith
    rw [hc'] at hc ⊢
    field_simp

/-- The two coordinates of the single circle at stage `σ` of its rounding. -/
def oneU (σ t : ℝ) : ℝ := (1 - σ) * ucoord t + σ * (4 * sn t)

/-- See `oneU`. -/
def oneW (σ t : ℝ) : ℝ := cn t * ((1 - σ) * mcoord t + σ * 4)

/-- The rounded coordinate `u` is increasing in the sine. -/
lemma oneU_lt {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {s t : ℝ} (h : sn s < sn t) :
    oneU σ s < oneU σ t := by
  have hu : ucoord s < ucoord t := by
    rcases le_or_gt 0 (sn s) with hs | hs
    · refine (pow_lt_pow_iff_left₀ (mul_nonneg hs (sqrt_nonneg _))
        (mul_nonneg (hs.trans h.le) (sqrt_nonneg _)) two_ne_zero).1 ?_
      rw [← ucoord, ← ucoord, ucoord_sq, ucoord_sq]
      exact strictMonoOn_gsq ⟨sq_nonneg _, sn_sq_le_one s⟩ ⟨sq_nonneg _, sn_sq_le_one t⟩
        (by nlinarith)
    · rcases le_or_gt (sn t) 0 with ht | ht
      · have key : (-ucoord t) < -ucoord s := by
          refine (pow_lt_pow_iff_left₀ (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg ht
            (sqrt_nonneg _))) (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hs.le
            (sqrt_nonneg _))) two_ne_zero).1 ?_
          rw [neg_sq, neg_sq, ← ucoord, ← ucoord, ucoord_sq, ucoord_sq]
          exact strictMonoOn_gsq ⟨sq_nonneg _, sn_sq_le_one t⟩ ⟨sq_nonneg _, sn_sq_le_one s⟩
            (by nlinarith)
        linarith
      · have := mul_neg_of_neg_of_pos hs (sqrt_pos.2 (ucoord_radicand_pos s))
        have := mul_pos ht (sqrt_pos.2 (ucoord_radicand_pos t))
        simp only [ucoord]
        linarith
  unfold oneU
  rcases h₁.lt_or_eq with h' | h'
  · nlinarith
  · rw [h']; linarith

lemma isFramedLinkBand_one {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    IsFramedLinkBand fun _ : Fin 1 => vband (oneU σ) (oneW σ) fun _ => 0 := by
  have hm : ∀ t, 0 < (1 - σ) * mcoord t + σ * 4 := fun t => by
    rcases h₀.lt_or_eq with h | h
    · nlinarith [mcoord_pos t]
    · rw [← h]; linarith [mcoord_pos t]
  refine isFramedLinkBand_vband
    (fun _ => (contDiff_const.mul contDiff_ucoord).add
      (contDiff_const.mul (contDiff_const.mul contDiff_sn)))
    (fun _ => contDiff_cn.mul ((contDiff_const.mul contDiff_mcoord).add contDiff_const))
    (fun _ => contDiff_const) (fun _ t => by
      simp [oneU, oneW, mcoord, ucoord_add_one, sn_add_one, cn_add_one])
    (fun i j s t hu hw _ => ⟨Subsingleton.elim i j, ?_⟩) fun _ t => ?_
  · have hS : sn s = sn t := by
      rcases lt_trichotomy (sn s) (sn t) with h | h | h
      · exact absurd hu (oneU_lt h₀ h₁ h).ne
      · exact h
      · exact absurd hu (oneU_lt h₀ h₁ h).ne'
    refine exists_eq_add_int hS ?_
    have hq : cn s ^ 2 = cn t ^ 2 := by
      have := sn_sq_add_cn_sq s
      have := sn_sq_add_cn_sq t
      rw [hS] at *
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with h | h
    · exact h
    · simp only [oneW, h] at hw
      have : cn t = 0 := by nlinarith [hm s, hm t]
      rw [h, this, neg_zero]
  · obtain ⟨a, ha, hd⟩ := deriv_ucoord t
    by_cases h0 : cn t = 0
    · right
      have hw : HasDerivAt (oneW σ) _ t := (hasDerivAt_cn t).mul
        (((contDiff_mcoord.differentiable (by simp) t).hasDerivAt.const_mul (1 - σ)).add_const
          (σ * 4))
      rw [hw.deriv, h0]
      have : sn t ≠ 0 := fun hs => by
        have := sn_sq_add_cn_sq t; rw [h0, hs] at this; norm_num at this
      simp [pi_ne_zero, this, (hm t).ne']
    · left
      have hu : HasDerivAt (oneU σ) _ t :=
        ((contDiff_ucoord.differentiable (by simp) t).hasDerivAt.const_mul (1 - σ)).add
          (((hasDerivAt_sn t).const_mul 4).const_mul σ)
      rw [hu.deriv, hd]
      have h4 : 0 < (1 - σ) * a + σ * 4 := by
        rcases h₀.lt_or_eq with h | h
        · nlinarith
        · rw [← h]; linarith
      intro h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) h0) h4.ne'
        (by linear_combination h)

/-- The single circle: the smoothing that joins east with north and west with south. -/
def oneCircle : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := 1
  band _ := vband (oneU 0) (oneW 0) fun _ => 0
  isFramedLinkBand := isFramedLinkBand_one le_rfl zero_le_one

/-- The parameter `sin²` of a point on one of the two circles. -/
def qcoord (t : ℝ) : ℝ := (1 - cn t) / 2

lemma qcoord_nonneg (t : ℝ) : 0 ≤ qcoord t := by
  unfold qcoord; nlinarith [sn_sq_add_cn_sq t, sq_nonneg (sn t)]

lemma qcoord_le_one (t : ℝ) : qcoord t ≤ 1 := by
  unfold qcoord; nlinarith [sn_sq_add_cn_sq t, sq_nonneg (sn t)]

lemma qcoord_mul (t : ℝ) : qcoord t * (1 - qcoord t) = sn t ^ 2 / 4 := by
  unfold qcoord; linear_combination -(1 / 4 : ℝ) * sn_sq_add_cn_sq t

/-- The square of the coordinate `u` along either of the two circles. -/
def twoSq (t : ℝ) : ℝ :=
  gsq (qcoord t) + 4 * Real.smoothTransition (2 - 8 * qcoord t) * bend (16 * sn t ^ 2)

lemma twoSq_pos (t : ℝ) : 0 < twoSq t := by
  have h0 := qcoord_nonneg t
  have h1 := qcoord_le_one t
  have hb : 0 ≤ 4 * Real.smoothTransition (2 - 8 * qcoord t) * bend (16 * sn t ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)) (bend_nonneg _)
  unfold twoSq
  rcases h0.lt_or_eq with h | h
  · have : 0 < gsq (qcoord t) := by
      simpa [gsq] using strictMonoOn_gsq ⟨le_rfl, zero_le_one⟩ ⟨h.le, h1⟩ h
    linarith
  · have hs : sn t ^ 2 = 0 := by have := qcoord_mul t; rw [← h] at this; linarith
    rw [← h, hs, gsq_of_le (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
    exact bend_pos (by norm_num)

lemma contDiff_twoSq : ContDiff ℝ ∞ twoSq := by
  have hq : ContDiff ℝ ∞ qcoord := (contDiff_const.sub contDiff_cn).div_const 2
  exact (hq.mul ((contDiff_const.mul (contDiff_const.sub hq)).add (contDiff_push.comp hq))).add
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul hq)))).mul
      (contDiff_bend.comp (contDiff_const.mul (contDiff_sn.pow 2))))

/-- The positive coordinate `u` of the two circles at stage `σ` of their rounding. -/
def twoU (σ t : ℝ) : ℝ := (1 - σ) * √(twoSq t) + σ * (9 - 4 * cn t)

lemma contDiff_twoU (σ : ℝ) : ContDiff ℝ ∞ (twoU σ) :=
  (contDiff_const.mul (contDiff_twoSq.sqrt fun t => (twoSq_pos t).ne')).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_cn)))

lemma twoU_pos {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (t : ℝ) : 0 < twoU σ t := by
  have h9 : 0 < 9 - 4 * cn t := by nlinarith [sn_sq_add_cn_sq t]
  have hs := sqrt_pos.2 (twoSq_pos t)
  unfold twoU
  rcases h₀.lt_or_eq with h | h
  · nlinarith
  · rw [← h]; linarith

lemma twoU_lt {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {s t : ℝ} (h : 0 < cn s)
    (hc : cn t = -cn s) : twoU σ s < twoU σ t := by
  have h2 : √(twoSq s) < √(twoSq t) := by
    refine sqrt_lt_sqrt (twoSq_pos s).le ?_
    have hq : qcoord t = 1 - qcoord s := by simp [qcoord, hc]; ring
    have hl : qcoord s < 1 / 2 := by simp only [qcoord]; linarith
    have hg := gsq_gap (qcoord_nonneg s) hl
    rw [twoSq, twoSq, hq,
      Real.smoothTransition.zero_of_nonpos (show 2 - 8 * (1 - qcoord s) ≤ 0 by linarith)]
    rcases lt_or_ge (qcoord s) (1 / 4) with hq4 | hq4
    · nlinarith [Real.smoothTransition.le_one (2 - 8 * qcoord s),
        Real.smoothTransition.nonneg (2 - 8 * qcoord s), bend_le (16 * sn s ^ 2),
        bend_nonneg (16 * sn s ^ 2)]
    · rw [Real.smoothTransition.zero_of_nonpos (show 2 - 8 * qcoord s ≤ 0 by linarith)]
      linarith
  unfold twoU
  rcases h₁.lt_or_eq with h' | h'
  · nlinarith
  · rw [h', hc]; linarith

lemma isFramedLinkBand_two {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    IsFramedLinkBand fun i : Fin 2 =>
      vband (fun t => ![1, -1] i * twoU σ t) (fun t => 4 * sn t) fun _ => 0 := by
  refine isFramedLinkBand_vband (fun _ => contDiff_const.mul (contDiff_twoU σ))
    (fun _ => contDiff_const.mul contDiff_sn) (fun _ => contDiff_const) (fun _ t => by
      simp [twoU, twoSq, qcoord, sn_add_one, cn_add_one])
    (fun i j s t hu hw _ => ?_) fun i t => ?_
  · have hij : i = j := by
      have := twoU_pos h₀ h₁ s
      have := twoU_pos h₀ h₁ t
      fin_cases i <;> fin_cases j <;> simp at hu <;> first | rfl | linarith
    subst hij
    refine ⟨rfl, exists_eq_add_int (by linarith) ?_⟩
    have hs : sn s = sn t := by linarith
    have hu' : twoU σ s = twoU σ t :=
      mul_left_cancel₀ (by fin_cases i <;> norm_num) hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cn s ^ 2 = cn t ^ 2 by
      have := sn_sq_add_cn_sq s; have := sn_sq_add_cn_sq t; rw [hs] at *; linarith) with h | h
    · exact h
    · rcases lt_trichotomy 0 (cn s) with hc | hc | hc
      · exact absurd hu' (twoU_lt h₀ h₁ hc (by linarith)).ne
      · linarith
      · exact absurd hu' (twoU_lt h₀ h₁ (show 0 < cn t by linarith) (by linarith)).ne'
  · by_cases h : cn t = 0
    swap
    · right
      rw [((hasDerivAt_sn t).const_mul 4).deriv]
      simp [pi_ne_zero, h]
    left
    have hq : qcoord t = 1 / 2 := by simp [qcoord, h]
    have hqd : HasDerivAt qcoord (π * sn t) t := by
      have := ((hasDerivAt_cn t).const_sub 1).div_const 2
      simp at this
      exact this.congr_deriv (by ring)
    have hev : twoSq =ᶠ[nhds t] fun x => gsq (qcoord x) := by
      filter_upwards [hqd.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (1 : ℝ) / 4 < qcoord t by rw [hq]; norm_num))] with x hx
      rw [twoSq, Real.smoothTransition.zero_of_nonpos (by
        have : (1 : ℝ) / 4 < qcoord x := hx
        linarith)]
      ring
    have hpd := (contDiff_push.differentiable (by simp) (qcoord t)).hasDerivAt
    have hg : HasDerivAt twoSq
        ((push (1 / 2) + 1 / 2 * deriv push (1 / 2)) * (π * sn t)) t := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have := (hqd.mul (((hqd.const_sub 1).const_mul 64).add (hpd.comp t hqd)))
      refine this.congr_deriv ?_
      simp only [Pi.add_apply, Function.comp_apply, hq]
      ring
    have hu : HasDerivAt (fun x => (![1, -1] i : ℝ) * twoU σ x) _ t :=
      (((hg.sqrt (twoSq_pos t).ne').const_mul (1 - σ)).add
        ((((hasDerivAt_cn t).const_mul 4).const_sub 9).const_mul σ)).const_mul (![1, -1] i : ℝ)
    rw [hu.deriv]
    have hs0 : sn t ≠ 0 := fun hs => by
      have := sn_sq_add_cn_sq t; rw [h, hs] at this; norm_num at this
    have hP := le_push (le_refl ((1 : ℝ) / 2))
    have hP' : 0 ≤ deriv push (1 / 2) := monotone_push.deriv_nonneg
    have hr := sqrt_pos.2 (twoSq_pos t)
    have hpos : 0 < (1 - σ) * ((push (1 / 2) + 1 / 2 * deriv push (1 / 2)) / (2 * √(twoSq t))) +
        σ * 8 := by
      have : 0 < (push (1 / 2) + 1 / 2 * deriv push (1 / 2)) / (2 * √(twoSq t)) :=
        div_pos (by linarith) (by positivity)
      rcases h₀.lt_or_eq with h' | h'
      · nlinarith
      · rw [← h']; linarith
    intro he
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by fin_cases i <;> norm_num) pi_ne_zero) hs0)
      hpos.ne' (Eq.trans ?_ he : (![1, -1] i : ℝ) * π * sn t * _ = 0)
    ring

/-- The two circles: the smoothing that joins west with north and east with south. -/
def twoCircles : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := 2
  band i := vband (fun t => ![1, -1] i * twoU 0 t) (fun t => 4 * sn t) fun _ => 0
  isFramedLinkBand := isFramedLinkBand_two le_rfl zero_le_one

/-- Circles of radius `4` in the horizontal plane with centres at `(u, w) = (a i, 0)`, framed
vertically, the `i`-th one started at the turn `δ i`. -/
def circles {n : ℕ} (a δ : Fin n → ℝ) (h : ∀ i j, i ≠ j → 8 < |a i - a j|) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := n
  band i := vband (fun t => a i + 4 * sn (t + δ i)) (fun t => 4 * cn (t + δ i)) fun _ => 0
  isFramedLinkBand := by
    have hs : ∀ c, ContDiff ℝ ∞ fun t => sn (t + c) := fun c =>
      contDiff_sn.comp (contDiff_id.add contDiff_const)
    have hc : ∀ c, ContDiff ℝ ∞ fun t => cn (t + c) := fun c =>
      contDiff_cn.comp (contDiff_id.add contDiff_const)
    refine isFramedLinkBand_vband (fun i => contDiff_const.add (contDiff_const.mul (hs _)))
      (fun i => contDiff_const.mul (hc _)) (fun _ => contDiff_const) (fun i t => by
        simp [show t + 1 + δ i = t + δ i + 1 by ring, sn_add_one, cn_add_one])
      (fun i j s t hu hw _ => ?_) fun i t => ?_
    · have hij : i = j := by
        by_contra hne
        have := h i j hne
        have h8 : |a i - a j| ≤ 8 := by
          have h₁ := abs_le.1 (abs_sin_le_one (2 * π * (s + δ i)))
          have h₂ := abs_le.1 (abs_sin_le_one (2 * π * (t + δ j)))
          rw [← sn] at h₁ h₂
          rw [abs_le]
          constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
        linarith
      subst hij
      obtain ⟨k, hk⟩ := exists_eq_add_int (show sn (s + δ i) = sn (t + δ i) by linarith)
        (show cn (s + δ i) = cn (t + δ i) by linarith)
      exact ⟨rfl, k, by linarith⟩
    · have hu : HasDerivAt (fun x => a i + 4 * sn (x + δ i)) _ t :=
        (((hasDerivAt_sn (t + δ i)).comp_add_const t (δ i)).const_mul 4).const_add (a i)
      have hw : HasDerivAt (fun x => 4 * cn (x + δ i)) _ t :=
        ((hasDerivAt_cn (t + δ i)).comp_add_const t (δ i)).const_mul 4
      rw [hu.deriv, hw.deriv]
      by_contra hne
      simp [pi_ne_zero] at hne
      have := sn_sq_add_cn_sq (t + δ i)
      rw [hne.1, hne.2] at this
      norm_num at this

/-- A single circle of radius `4` with centre at `(u, w) = (a, 0)`, started at the turn `δ`. -/
def circle (a δ : ℝ) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  circles (n := 1) (fun _ => a) (fun _ => δ) fun i j h => absurd (Subsingleton.elim i j) h

/-- Circles with the centres `(9, 0)` and `(-9, 0)` in the coordinates `(u, w)`. -/
def twoRound : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  circles ![9, -9] ![-(1 / 4), 1 / 4] fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num

lemma sn_sub_quarter (t : ℝ) : sn (t + -(1 / 4)) = -cn t := by
  rw [sn, cn, show 2 * π * (t + -(1 / 4)) = 2 * π * t - π / 2 by ring, sin_sub_pi_div_two]

lemma cn_sub_quarter (t : ℝ) : cn (t + -(1 / 4)) = sn t := by
  rw [sn, cn, show 2 * π * (t + -(1 / 4)) = 2 * π * t - π / 2 by ring, cos_sub_pi_div_two]

lemma sn_quarter_sub (t : ℝ) : sn (-t + 1 / 4) = cn t := by
  rw [sn, cn, show 2 * π * (-t + 1 / 4) = π / 2 - 2 * π * t by ring, sin_pi_div_two_sub]

lemma cn_quarter_sub (t : ℝ) : cn (-t + 1 / 4) = sn t := by
  rw [sn, cn, show 2 * π * (-t + 1 / 4) = π / 2 - 2 * π * t by ring, cos_pi_div_two_sub]

lemma oneCircle_isotopyStep : FramedLink.IsotopyStep oneCircle (circle 0 0) := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨Equiv.refl _, fun _ => false, fun _ p => lift (pt (oneU (Real.smoothTransition p.1) p.2)
      (oneW (Real.smoothTransition p.1) p.2) 0), fun _ => ?_, fun s => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · exact contMDiff_vband (((contDiff_const.sub hsm).mul (contDiff_ucoord.comp contDiff_snd)).add
      (hsm.mul (contDiff_const.mul (contDiff_sn.comp contDiff_snd))))
      ((contDiff_cn.comp contDiff_snd).mul (((contDiff_const.sub hsm).mul
        (contDiff_mcoord.comp contDiff_snd)).add (hsm.mul contDiff_const))) contDiff_const
  · exact isFramedLinkBand_one (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  · simp [oneCircle, vband]
  · simp [circle, circles, vband, oneU, oneW, mul_comm]

lemma twoCircles_isotopyStep : FramedLink.IsotopyStep twoCircles twoRound := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨Equiv.refl _, ![false, true], fun i p => lift (pt
      (![1, -1] i * twoU (Real.smoothTransition p.1) p.2) (4 * sn p.2) 0), fun _ => ?_,
    fun s => ?_, fun i t => ?_, fun i t => ?_⟩
  · exact contMDiff_vband (contDiff_const.mul (((contDiff_const.sub hsm).mul
      ((contDiff_twoSq.comp contDiff_snd).sqrt fun p => (twoSq_pos p.2).ne')).add
      (hsm.mul (contDiff_const.sub (contDiff_const.mul (contDiff_cn.comp contDiff_snd))))))
      (contDiff_const.mul (contDiff_sn.comp contDiff_snd)) contDiff_const
  · exact isFramedLinkBand_two (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  · simp [twoCircles, vband]
  · revert i
    refine Fin.forall_fin_two.2 ⟨congrArg lift (pt_eq_iff.2 ⟨?_, ?_, rfl⟩),
      congrArg lift (pt_eq_iff.2 ⟨?_, ?_, rfl⟩)⟩
    · change (1 : ℝ) * twoU (Real.smoothTransition 1) t = 9 + 4 * sn (t + -(1 / 4))
      rw [Real.smoothTransition.one, sn_sub_quarter, twoU]; ring
    · change 4 * sn t = 4 * cn (t + -(1 / 4))
      rw [cn_sub_quarter]
    · change (-1 : ℝ) * twoU (Real.smoothTransition 1) t = -9 + 4 * sn (-t + 1 / 4)
      rw [Real.smoothTransition.one, sn_quarter_sub, twoU]; ring
    · change 4 * sn t = 4 * cn (-t + 1 / 4)
      rw [cn_quarter_sub]

/-! ### The points of the three links -/

lemma exists_pt (p : EuclideanSpace ℝ (Fin 3)) : p = pt (p 0 - p 1) (p 0 + p 1) (p 2) := by
  ext i; fin_cases i <;> simp

lemma pt_mem_modelBox {u w z : ℝ} : pt u w z ∈ modelBox ↔ |u + w| < 2 ∧ |w - u| < 2 ∧ |z| < 1 := by
  simp [modelBox, Fin.forall_fin_succ, abs_div, div_lt_one]

lemma abs_lt_two_of_mem_modelBox {u w z : ℝ} (h : pt u w z ∈ modelBox) : |u| < 2 ∧ |w| < 2 := by
  rw [pt_mem_modelBox] at h
  simp only [abs_lt] at h ⊢
  exact ⟨⟨by linarith [h.1.1, h.2.1.2], by linarith [h.1.2, h.2.1.1]⟩,
    ⟨by linarith [h.1.1, h.2.1.1], by linarith [h.1.2, h.2.1.2]⟩⟩

lemma pt_mem_modelBox_of_sq_lt {u w z : ℝ} (hu : u ^ 2 < 1) (hw : w ^ 2 < 1) (hz : |z| < 1) :
    pt u w z ∈ modelBox := by
  rw [sq_lt_one_iff_abs_lt_one] at hu hw
  rw [abs_lt] at hu hw
  rw [pt_mem_modelBox, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz⟩

/-- The common part of the three links outside the cube. -/
def outer : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ (p 0 - p 1) ^ 2 = gsq q ∧
    (p 0 + p 1) ^ 2 = 64 * (q * (1 - q))} \ modelBox

lemma pt_mem_outer {u w z : ℝ} : pt u w z ∈ outer ↔
    (z = 0 ∧ ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ u ^ 2 = gsq q ∧ w ^ 2 = 64 * (q * (1 - q))) ∧
      pt u w z ∉ modelBox := by
  simp only [outer, Set.mem_sdiff, Set.mem_ofPred_eq, pt_zero, pt_one, pt_two]
  rw [show (u + w) / 2 - (w - u) / 2 = u by ring, show (u + w) / 2 + (w - u) / 2 = w by ring]

lemma mem_kink_image {u w z : ℝ} : pt u w z ∈ kink.image ↔
    ∃ t, ucoord t = u ∧ wcoord t = w ∧ zcoord t = z := by
  simp [FramedLink.mem_image, kink, vband, lift, pt_eq_iff]

lemma mem_oneCircle_image {u w z : ℝ} : pt u w z ∈ oneCircle.image ↔
    ∃ t, ucoord t = u ∧ cn t * mcoord t = w ∧ 0 = z := by
  simp [FramedLink.mem_image, oneCircle, vband, lift, pt_eq_iff, oneU, oneW]

lemma mem_twoCircles_image {u w z : ℝ} : pt u w z ∈ twoCircles.image ↔
    ∃ t, |u| = √(twoSq t) ∧ 4 * sn t = w ∧ 0 = z := by
  simp only [FramedLink.mem_image, twoCircles, vband, lift, pt_eq_iff, twoU, sub_zero, one_mul,
    zero_mul, add_zero]
  constructor
  · rintro ⟨i, t, hu, hw, hz⟩
    refine ⟨t, ?_, hw, hz⟩
    subst hu
    revert i
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · rintro ⟨t, hu, hw, hz⟩
    rcases abs_choice u with h | h
    · exact ⟨0, t, by simp [← hu, h], hw, hz⟩
    · exact ⟨1, t, by simp [← hu, h], hw, hz⟩

lemma bend_wcoord_outside {t : ℝ} {z : ℝ} (h : pt (ucoord t) (wcoord t) z ∉ modelBox)
    (hz : |z| < 1) (hc : 1 / 2 < cn t) : bend (wcoord t ^ 2) = 0 := by
  by_contra hb
  refine h (pt_mem_modelBox_of_sq_lt ?_ (by linarith [lt_of_bend_ne_zero hb]) hz)
  have hw := wcoord_sq t
  have h1 := sn_sq_add_cn_sq t
  have : gsq (sn t ^ 2) = wcoord t ^ 2 := by
    rw [hw, gsq_of_le (by nlinarith [lt_of_bend_ne_zero hb])]
  rw [ucoord_sq, this]
  linarith [lt_of_bend_ne_zero hb]

lemma abs_zcoord_lt (t : ℝ) : |zcoord t| < 1 := by
  rw [zcoord, abs_mul, abs_of_nonneg (bend_nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  nlinarith [bend_le (wcoord t ^ 2), bend_nonneg (wcoord t ^ 2),
    Real.smoothTransition.nonneg (4 * cn t - 2), Real.smoothTransition.le_one (4 * cn t - 2)]

/-- Points of the figure eight are found from the squares of two coordinates and their signs. -/
lemma exists_turn {u w q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (hu : u ^ 2 = gsq q) :
    ∃ t, sn t ^ 2 = q ∧ ucoord t = u ∧ 0 ≤ cn t * w := by
  obtain ⟨σ, hσ, hσu⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * √q * √(gsq q) = √q * u := by
    rcases le_or_gt 0 u with h | h
    · exact ⟨1, by norm_num, by rw [← hu, sqrt_sq h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [← hu, sqrt_sq_eq_abs, abs_of_neg h]; ring⟩
  obtain ⟨τ, hτ, hτw⟩ : ∃ τ : ℝ, τ ^ 2 = 1 ∧ 0 ≤ τ * w := by
    rcases le_or_gt 0 w with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨t, ht, ht'⟩ := exists_sn_cn (S := σ * √q) (C := τ * √(1 - q))
    (by rw [mul_pow, mul_pow, hσ, hτ, sq_sqrt h₀, sq_sqrt (by linarith)]; ring)
  have hq : sn t ^ 2 = q := by rw [ht, mul_pow, hσ, sq_sqrt h₀, one_mul]
  refine ⟨t, hq, ?_, by rw [ht', mul_right_comm]; exact mul_nonneg hτw (sqrt_nonneg _)⟩
  rcases h₀.lt_or_eq with h | h
  · have e : ucoord t = σ * √(gsq q) := by
      rw [ucoord, ht, mul_assoc, gsq, sqrt_mul h₀, mul_pow, hσ, one_mul, sq_sqrt h₀]
      congr 2
      rw [show cn t ^ 2 = 1 - q by linarith [sn_sq_add_cn_sq t]]
    rw [e]
    exact mul_left_cancel₀ (sqrt_pos.2 h).ne' (by linear_combination hσu)
  · rw [← h] at hu hq
    have hs : sn t = 0 := pow_eq_zero_iff two_ne_zero |>.1 hq
    rw [ucoord, hs, zero_mul]
    exact (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hu, gsq, zero_mul])).symm

lemma kink_image_diff_modelBox : kink.image \ modelBox = outer := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  rw [Set.mem_sdiff, mem_kink_image, pt_mem_outer]
  constructor
  · rintro ⟨⟨t, rfl, rfl, rfl⟩, h⟩
    refine ⟨⟨?_, sn t ^ 2, sq_nonneg _, sn_sq_le_one t, ucoord_sq t, wcoord_sq t⟩, h⟩
    rcases le_or_gt (cn t) (1 / 2) with hc | hc
    · rw [zcoord, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · rw [zcoord, bend_wcoord_outside h (abs_zcoord_lt t) hc, zero_mul]
  · rintro ⟨⟨rfl, q, h₀, h₁, hu, hw⟩, h⟩
    obtain ⟨t, hq, htu, htw⟩ := exists_turn (w := w * u) h₀ h₁ hu
    have hwt : wcoord t = w := by
      have hsq : wcoord t ^ 2 = w ^ 2 := by rw [wcoord_sq, hq, hw]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      · exact e
      by_cases hs : sn t = 0
      · rw [show wcoord t = 0 by simp [wcoord, hs]] at e ⊢; linarith
      · have hs' : 0 ≤ u * sn t := by
          rw [← htu, ucoord, mul_right_comm]
          exact mul_nonneg (mul_self_nonneg _) (sqrt_nonneg _)
        have hu0 : u ≠ 0 := fun h0 => hs (sn_eq_of_ucoord_eq (t := 0)
          (htu.trans (by simp [h0, ucoord, sn])) |>.trans (by simp [sn]))
        have hp : 0 < u * sn t := hs'.lt_of_ne (mul_ne_zero hu0 hs).symm
        have hk : wcoord t * u * (cn t * w * u) =
            8 * (u * sn t) * (cn t ^ 2) * (w * u) := by rw [wcoord]; ring
        rw [e] at hk
        have : cn t * (w * u) = 0 := by
          rw [wcoord] at e
          have h2 : 8 * (u * sn t) * (cn t * (w * u)) = -(w * u) ^ 2 := by
            linear_combination (w * u ^ 2) * e
          nlinarith [mul_nonneg hp.le htw, sq_nonneg (w * u)]
        rcases mul_eq_zero.1 this with h' | h'
        · have e0 : wcoord t = 0 := by simp [wcoord, h']
          rw [e0] at hsq ⊢
          exact ((pow_eq_zero_iff two_ne_zero).1 (hsq.symm.trans (by norm_num))).symm
        · rcases mul_eq_zero.1 h' with h' | h'
          · rw [e, h', neg_zero]
          · exact absurd h' hu0
    refine ⟨⟨t, htu, hwt, ?_⟩, h⟩
    rcases le_or_gt (cn t) (1 / 2) with hc | hc
    · rw [zcoord, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · rw [zcoord, bend_wcoord_outside (z := 0) (by rwa [htu, hwt]) (by norm_num) hc, zero_mul]

lemma oneCircle_image_diff_modelBox : oneCircle.image \ modelBox = outer := by
  have key : ∀ t, pt (ucoord t) (cn t * mcoord t) 0 ∉ modelBox → bend (ucoord t ^ 2) = 0 := by
    intro t h
    by_contra hb
    refine h (pt_mem_modelBox_of_sq_lt (by linarith [lt_of_bend_ne_zero hb]) ?_ (by norm_num))
    rw [cn_mul_mcoord_sq]
    have := le_gsq (sq_nonneg (sn t))
    rw [← ucoord_sq] at this
    linarith [lt_of_bend_ne_zero hb, bend_le (ucoord t ^ 2)]
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  rw [Set.mem_sdiff, mem_oneCircle_image, pt_mem_outer]
  constructor
  · rintro ⟨⟨t, rfl, rfl, rfl⟩, h⟩
    exact ⟨⟨rfl, sn t ^ 2, sq_nonneg _, sn_sq_le_one t, ucoord_sq t,
      by rw [cn_mul_mcoord_sq, key t h]; ring⟩, h⟩
  · rintro ⟨⟨rfl, q, h₀, h₁, hu, hw⟩, h⟩
    obtain ⟨t, hq, htu, htw⟩ := exists_turn (w := w) h₀ h₁ hu
    have hb : bend (ucoord t ^ 2) = 0 := by
      by_contra hb
      refine h (pt_mem_modelBox_of_sq_lt (by rw [← htu]; linarith [lt_of_bend_ne_zero hb]) ?_
        (by norm_num))
      have := le_gsq h₀
      rw [← hu, ← htu] at this
      linarith [lt_of_bend_ne_zero hb]
    refine ⟨⟨t, htu, ?_, rfl⟩, h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (cn t * mcoord t) ^ 2 = w ^ 2 by
      rw [cn_mul_mcoord_sq, hb, hq, hw]; ring) with e | e
    · exact e
    · have : cn t * mcoord t * w ≤ 0 := by rw [e]; nlinarith
      have h2 : cn t * w = 0 :=
        le_antisymm (by nlinarith [mcoord_pos t]) htw
      rcases mul_eq_zero.1 h2 with h' | h'
      · rw [h', zero_mul] at e ⊢; linarith
      · rw [h'] at e ⊢; linarith

lemma twoSq_eq {t : ℝ} (h : 1 / 4 ≤ qcoord t ∨ bend (16 * sn t ^ 2) = 0) :
    twoSq t = gsq (qcoord t) := by
  rcases h with h | h
  · rw [twoSq, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  · rw [twoSq, h]; ring

lemma bend_twoCircles_outside {t u : ℝ} (h : pt u (4 * sn t) 0 ∉ modelBox)
    (hu : u ^ 2 ≤ gsq (qcoord t) + 1 / 4) :
    1 / 4 ≤ qcoord t ∨ bend (16 * sn t ^ 2) = 0 := by
  by_contra hn
  push Not at hn
  have h16 := lt_of_bend_ne_zero hn.2
  refine h (pt_mem_modelBox_of_sq_lt ?_ (by nlinarith) (by norm_num))
  rw [gsq_of_le hn.1.le, qcoord_mul] at hu
  linarith

lemma twoCircles_image_diff_modelBox : twoCircles.image \ modelBox = outer := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  rw [Set.mem_sdiff, mem_twoCircles_image, pt_mem_outer]
  constructor
  · rintro ⟨⟨t, hu, rfl, rfl⟩, h⟩
    have hu2 : u ^ 2 = twoSq t := by rw [← sq_abs, hu, sq_sqrt (twoSq_pos t).le]
    have hb := bend_twoCircles_outside h (by
      rw [hu2, twoSq]
      nlinarith [Real.smoothTransition.le_one (2 - 8 * qcoord t), bend_le (16 * sn t ^ 2),
        Real.smoothTransition.nonneg (2 - 8 * qcoord t), bend_nonneg (16 * sn t ^ 2)])
    exact ⟨⟨rfl, qcoord t, qcoord_nonneg t, qcoord_le_one t, by rw [hu2, twoSq_eq hb],
      by rw [qcoord_mul]; ring⟩, h⟩
  · rintro ⟨⟨rfl, q, h₀, h₁, hu, hw⟩, h⟩
    obtain ⟨t, ht, ht'⟩ := exists_sn_cn (S := w / 4) (C := 1 - 2 * q)
      (by linear_combination (1 / 16 : ℝ) * hw)
    have hq : qcoord t = q := by rw [qcoord, ht']; ring
    have hb := bend_twoCircles_outside (t := t) (u := u)
      (by rwa [show 4 * sn t = w by rw [ht]; ring]) (by rw [hq, hu]; norm_num)
    refine ⟨⟨t, ?_, by rw [ht]; ring, rfl⟩, h⟩
    rw [twoSq_eq hb, hq, ← hu, sqrt_sq_eq_abs]

lemma exists_q {x : ℝ} (hx : x ^ 2 ≤ 8) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 / 4 ∧ 64 * (q * (1 - q)) = x ^ 2 := by
  have h : 0 ≤ 1 - x ^ 2 / 16 := by linarith
  refine ⟨(1 - √(1 - x ^ 2 / 16)) / 2, ?_, ?_, ?_⟩
  · have : √(1 - x ^ 2 / 16) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    linarith
  · have : (1 : ℝ) / 2 ≤ √(1 - x ^ 2 / 16) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  · linear_combination -16 * sq_sqrt h

lemma sn_sq_le_of_mem_modelBox {t w z : ℝ} (h : pt (ucoord t) w z ∈ modelBox) :
    sn t ^ 2 ≤ 1 / 8 := by
  refine le_quarter_of_gsq_lt (sq_nonneg _) (sn_sq_le_one t) ?_
  have := abs_lt.1 (abs_lt_two_of_mem_modelBox h).1
  rw [← ucoord_sq]
  nlinarith

/-- Inside the cube the figure eight is the two axes, the first raised over the origin. -/
lemma kink_image_inter_modelBox : kink.image ∩ modelBox =
    ({p | p 1 = 0 ∧ p 2 = bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0}) ∩ modelBox := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [Set.mem_inter_iff, mem_kink_image, Set.mem_union, Set.mem_ofPred_eq, pt_zero, pt_one,
    pt_two]
  constructor
  · rintro ⟨⟨t, rfl, rfl, rfl⟩, h⟩
    refine ⟨?_, h⟩
    have hq := sn_sq_le_of_mem_modelBox h
    have hu : ucoord t = 8 * sn t * |cn t| := by
      rw [ucoord, push_eq_zero (by linarith), add_zero,
        show 64 * cn t ^ 2 = (8 * |cn t|) ^ 2 by rw [mul_pow, sq_abs]; norm_num,
        sqrt_sq (by positivity)]
      ring
    rcases le_or_gt 0 (cn t) with hc | hc
    · left
      have hc' : 3 / 4 ≤ cn t := by nlinarith [sn_sq_add_cn_sq t]
      rw [hu, abs_of_nonneg hc, zcoord, Real.smoothTransition.one_of_one_le (by linarith),
        mul_one, wcoord]
      refine ⟨by ring, ?_⟩
      congr 2
      ring
    · right
      rw [hu, abs_of_neg hc, zcoord, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
        wcoord]
      exact ⟨by ring, rfl⟩
  · rintro ⟨hp, h⟩
    refine ⟨?_, h⟩
    have hw2 : w ^ 2 ≤ 8 := by
      have := abs_lt.1 (abs_lt_two_of_mem_modelBox h).2
      nlinarith
    obtain ⟨q, h₀, h₁, hq⟩ := exists_q hw2
    have hS2 : √q ^ 2 = q := sq_sqrt h₀
    have hC2 : √(1 - q) ^ 2 = 1 - q := sq_sqrt (by linarith)
    obtain ⟨τ, hτ, hτu, hτz⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ u = τ * w ∧
        (τ = 1 → z = bend (((u + w) / 2) ^ 2)) ∧ (τ = -1 → z = 0) := by
      rcases hp with hp | hp
      · exact ⟨1, .inl rfl, by linarith [hp.1], fun _ => hp.2, fun h => by norm_num at h⟩
      · exact ⟨-1, .inr rfl, by linarith [hp.1], fun h => by norm_num at h, fun _ => hp.2⟩
    have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    obtain ⟨σ, hσ, hσw⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 8 * (σ * √q) * √(1 - q) = u := by
      have e : (8 * √q * √(1 - q)) ^ 2 = u ^ 2 := by
        rw [hτu, mul_pow τ, hτ2, mul_pow, mul_pow, hS2, hC2]; linear_combination hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
      · exact ⟨1, by norm_num, by linear_combination e⟩
      · exact ⟨-1, by norm_num, by linear_combination -1 * e⟩
    obtain ⟨t, ht, ht'⟩ := exists_sn_cn (S := σ * √q) (C := τ * √(1 - q))
      (by rw [mul_pow, mul_pow, hσ, hτ2, hS2, hC2]; ring)
    have hwt : wcoord t = w := by
      rw [wcoord, ht, ht']
      linear_combination τ * hσw + τ * hτu + w * hτ2
    refine ⟨t, ?_, hwt, ?_⟩
    · rw [ucoord, ht, ht', mul_pow τ, hτ2, hC2, mul_pow, hσ, hS2, one_mul, one_mul,
        push_eq_zero h₁, add_zero, sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
      linear_combination hσw
    · have hc : (3 : ℝ) / 4 ≤ √(1 - q) := Real.le_sqrt_of_sq_le (by linarith)
      rw [zcoord, hwt, ht']
      rcases hτ with rfl | rfl
      · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, hτz.1 rfl, hτu]
        congr 2
        ring
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, hτz.2 rfl]

/-- Inside the cube the single circle is the smoothing in the first and third quadrants. -/
lemma oneCircle_image_inter_modelBox : oneCircle.image ∩ modelBox =
    {p | p 0 * p 1 = bend ((p 0 - p 1) ^ 2) ∧ p 2 = 0} ∩ modelBox := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [Set.mem_inter_iff, mem_oneCircle_image, Set.mem_ofPred_eq, pt_zero, pt_one, pt_two,
    show (u + w) / 2 - (w - u) / 2 = u by ring]
  have e : (u + w) / 2 * ((w - u) / 2) = (w ^ 2 - u ^ 2) / 4 := by ring
  rw [e]
  constructor
  · rintro ⟨⟨t, rfl, rfl, rfl⟩, h⟩
    refine ⟨⟨?_, rfl⟩, h⟩
    have hq := sn_sq_le_of_mem_modelBox h
    rw [cn_mul_mcoord_sq, ← gsq_of_le (show sn t ^ 2 ≤ 1 / 4 by linarith), ← ucoord_sq]
    ring
  · rintro ⟨⟨hp, rfl⟩, h⟩
    refine ⟨?_, h⟩
    have hu2 : u ^ 2 ≤ 8 := by
      have := abs_lt.1 (abs_lt_two_of_mem_modelBox h).1
      nlinarith
    obtain ⟨q, h₀, h₁, hq⟩ := exists_q hu2
    obtain ⟨t, htq, htu, htw⟩ := exists_turn (w := w) h₀ (by linarith : q ≤ 1)
      (by rw [gsq_of_le h₁, hq])
    refine ⟨t, htu, ?_, rfl⟩
    have hsq : (cn t * mcoord t) ^ 2 = w ^ 2 := by
      rw [cn_mul_mcoord_sq, htq, hq, htu]; linarith
    have hc : cn t ≠ 0 := fun h0 => by
      have := sn_sq_add_cn_sq t; rw [h0, htq] at this; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · have : cn t * mcoord t * w ≤ 0 := by rw [e]; nlinarith
      have h2 : cn t * w = 0 := le_antisymm (by nlinarith [mcoord_pos t]) htw
      have hw0 := (mul_eq_zero.1 h2).resolve_left hc
      rw [hw0] at e ⊢
      linarith

/-- Inside the cube the two circles are the smoothing in the second and fourth quadrants. -/
lemma twoCircles_image_inter_modelBox : twoCircles.image ∩ modelBox =
    {p | p 0 * p 1 = -bend ((p 0 + p 1) ^ 2) ∧ p 2 = 0} ∩ modelBox := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [Set.mem_inter_iff, mem_twoCircles_image, Set.mem_ofPred_eq, pt_zero, pt_one, pt_two,
    show (u + w) / 2 + (w - u) / 2 = w by ring]
  have e : (u + w) / 2 * ((w - u) / 2) = (w ^ 2 - u ^ 2) / 4 := by ring
  rw [e]
  constructor
  · rintro ⟨⟨t, hu, rfl, rfl⟩, h⟩
    refine ⟨⟨?_, rfl⟩, h⟩
    have hu2 : u ^ 2 = twoSq t := by rw [← sq_abs, hu, sq_sqrt (twoSq_pos t).le]
    have hlt : u ^ 2 < 4 := by
      have := abs_lt.1 (abs_lt_two_of_mem_modelBox h).1
      nlinarith
    have hq : qcoord t ≤ 1 / 8 := le_quarter_of_gsq_lt (qcoord_nonneg t) (qcoord_le_one t) (by
      rw [hu2, twoSq] at hlt
      nlinarith [Real.smoothTransition.nonneg (2 - 8 * qcoord t), bend_nonneg (16 * sn t ^ 2)])
    rw [hu2, twoSq, Real.smoothTransition.one_of_one_le (by linarith), gsq_of_le (by linarith),
      qcoord_mul, show (4 * sn t) ^ 2 = 16 * sn t ^ 2 by ring]
    ring
  · rintro ⟨⟨hp, rfl⟩, h⟩
    refine ⟨?_, h⟩
    have hw4 : w ^ 2 < 4 := by
      have := abs_lt.1 (abs_lt_two_of_mem_modelBox h).2
      nlinarith
    obtain ⟨q, h₀, h₁, hq⟩ := exists_q (show w ^ 2 ≤ 8 by linarith)
    have hq8 : q ≤ 1 / 8 :=
      le_quarter_of_gsq_lt h₀ (by linarith) (by rw [gsq_of_le h₁, hq]; linarith)
    obtain ⟨t, ht, ht'⟩ := exists_sn_cn (S := w / 4) (C := 1 - 2 * q)
      (by linear_combination (-1 / 16 : ℝ) * hq)
    have hqc : qcoord t = q := by rw [qcoord, ht']; ring
    refine ⟨t, ?_, by rw [ht]; ring, rfl⟩
    rw [← sqrt_sq_eq_abs]
    congr 1
    rw [twoSq, hqc, Real.smoothTransition.one_of_one_le (by linarith), gsq_of_le h₁, hq, ht,
      show 16 * (w / 4) ^ 2 = w ^ 2 by ring]
    linarith


end Canon.Skein.Closure
