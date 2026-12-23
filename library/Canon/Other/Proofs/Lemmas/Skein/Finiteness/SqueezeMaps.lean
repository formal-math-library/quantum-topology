import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Supported squeezes of a vector space

The squeeze `squeezeFun c d κ` multiplies the numbers within `c` of zero by `1 - κ`, fixes those
beyond `d` and has positive derivative. Applied to a linear coordinate it gives a lateral squeeze
of a vector space, applied to the norm a radial one; both are injective immersions.
-/

noncomputable section

open Real Function
open scoped ContDiff

namespace Canon.Skein

/-- The smooth even cut-off that is one within `c` of zero and vanishes beyond `d`. -/
def evenCutoff (c d x : ℝ) : ℝ := smoothTransition ((d ^ 2 - x ^ 2) / (d ^ 2 - c ^ 2))

/-- Multiplication by `1 - κ` near zero, the identity far from zero. -/
def squeezeFun (c d κ x : ℝ) : ℝ := x * (1 - κ * evenCutoff c d x)

variable {c d κ : ℝ}

/-- The cut-off takes values from zero to one. -/
lemma evenCutoff_mem (c d x : ℝ) : 0 ≤ evenCutoff c d x ∧ evenCutoff c d x ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The cut-off is one within `c` of zero. -/
lemma evenCutoff_of_abs_le (hc : 0 ≤ c) (hcd : c < d) {x : ℝ} (hx : |x| ≤ c) :
    evenCutoff c d x = 1 := by
  refine smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith [sq_abs x, abs_nonneg x]

/-- The cut-off vanishes beyond `d`. -/
lemma evenCutoff_of_le_abs (hc : 0 ≤ c) (hcd : c < d) {x : ℝ} (hx : d ≤ |x|) :
    evenCutoff c d x = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x]) (by nlinarith))

/-- The cut-off is smooth. -/
lemma contDiff_evenCutoff (c d : ℝ) : ContDiff ℝ ∞ (evenCutoff c d) :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The squeeze is smooth in both variables. -/
lemma contDiff_squeezeFun (c d : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => squeezeFun c d p.1 p.2 :=
  contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul
    ((contDiff_evenCutoff c d).comp contDiff_snd)))

/-- The cut-off does not increase away from zero. -/
lemma mul_deriv_evenCutoff_nonpos (hc : 0 ≤ c) (hcd : c < d) (x : ℝ) :
    x * deriv (evenCutoff c d) x ≤ 0 := by
  have hi : HasDerivAt (fun y : ℝ => (d ^ 2 - y ^ 2) / (d ^ 2 - c ^ 2))
      (-(2 * x) / (d ^ 2 - c ^ 2)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub (d ^ 2)).div_const (d ^ 2 - c ^ 2)
  have hs : HasDerivAt smoothTransition (deriv smoothTransition ((d ^ 2 - x ^ 2) / (d ^ 2 - c ^ 2)))
      ((d ^ 2 - x ^ 2) / (d ^ 2 - c ^ 2)) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h := smoothTransition.monotone.deriv_nonneg (x := (d ^ 2 - x ^ 2) / (d ^ 2 - c ^ 2))
  show x * deriv (smoothTransition ∘ fun y : ℝ => (d ^ 2 - y ^ 2) / (d ^ 2 - c ^ 2)) x ≤ 0
  rw [(hs.comp x hi).deriv]
  have hd : 0 < d ^ 2 - c ^ 2 := by nlinarith
  have e : x * (deriv smoothTransition ((d ^ 2 - x ^ 2) / (d ^ 2 - c ^ 2)) *
      (-(2 * x) / (d ^ 2 - c ^ 2))) = -(2 * x ^ 2 *
        deriv smoothTransition ((d ^ 2 - x ^ 2) / (d ^ 2 - c ^ 2)) / (d ^ 2 - c ^ 2)) := by ring
  rw [e, neg_nonpos]
  positivity

/-- The derivative of the squeeze in its variable. -/
lemma hasDerivAt_squeezeFun (c d κ x : ℝ) : HasDerivAt (squeezeFun c d κ)
    (1 - κ * evenCutoff c d x - κ * (x * deriv (evenCutoff c d) x)) x := by
  have h : HasDerivAt (evenCutoff c d) (deriv (evenCutoff c d) x) x :=
    ((contDiff_evenCutoff c d).differentiable (by simp) x).hasDerivAt
  exact ((hasDerivAt_id x).mul ((h.const_mul κ).const_sub 1)).congr_deriv (by simp; ring)

/-- The squeeze has positive derivative. -/
lemma deriv_squeezeFun_pos (hc : 0 ≤ c) (hcd : c < d) (hκ0 : 0 ≤ κ) (hκ : κ < 1) (x : ℝ) :
    0 < 1 - κ * evenCutoff c d x - κ * (x * deriv (evenCutoff c d) x) := by
  have h1 := mul_le_mul_of_nonneg_left (evenCutoff_mem c d x).2 hκ0
  have h2 := mul_nonpos_of_nonneg_of_nonpos hκ0 (mul_deriv_evenCutoff_nonpos hc hcd x)
  linarith

/-- The squeeze is increasing. -/
lemma strictMono_squeezeFun (hc : 0 ≤ c) (hcd : c < d) (hκ0 : 0 ≤ κ) (hκ : κ < 1) :
    StrictMono (squeezeFun c d κ) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_squeezeFun c d κ x).deriv]
    exact deriv_squeezeFun_pos hc hcd hκ0 hκ x

/-- The squeeze moves no number away from zero. -/
lemma abs_squeezeFun_le (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (x : ℝ) : |squeezeFun c d κ x| ≤ |x| := by
  have h1 := (evenCutoff_mem c d x).1
  have h2 := (evenCutoff_mem c d x).2
  rw [squeezeFun, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith

/-- Near zero the squeeze is multiplication by `1 - κ`. -/
lemma squeezeFun_of_abs_le (hc : 0 ≤ c) (hcd : c < d) {x : ℝ} (hx : |x| ≤ c) :
    squeezeFun c d κ x = (1 - κ) * x := by
  rw [squeezeFun, evenCutoff_of_abs_le hc hcd hx]; ring

variable {V : Type*} [NormedAddCommGroup V]

/-- The lateral squeeze in the direction `n`: the coordinate `ℓ` is squeezed by `t` times `χ`. -/
def lateralSqueeze [NormedSpace ℝ V] (ℓ : V →L[ℝ] ℝ) (n : V) (χ : V → ℝ) (c d t : ℝ) (q : V) :
    V :=
  q + (squeezeFun c d (t * χ q) (ℓ q) - ℓ q) • n

section Lateral

variable [NormedSpace ℝ V] {ℓ : V →L[ℝ] ℝ} {n : V} {χ : V → ℝ} {t : ℝ}

/-- The lateral squeeze is smooth in its parameter and its point. -/
lemma contDiff_lateralSqueeze (hχ : ContDiff ℝ ∞ χ) (c d : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × V => lateralSqueeze ℓ n χ c d p.1 p.2 :=
  contDiff_snd.add ((((contDiff_squeezeFun c d).comp
    ((contDiff_fst.mul (hχ.comp contDiff_snd)).prodMk (ℓ.contDiff.comp contDiff_snd))).sub
      (ℓ.contDiff.comp contDiff_snd)).smul contDiff_const)

/-- The lateral squeeze squeezes the coordinate. -/
lemma coord_lateralSqueeze (hn : ℓ n = 1) (t : ℝ) (q : V) :
    ℓ (lateralSqueeze ℓ n χ c d t q) = squeezeFun c d (t * χ q) (ℓ q) := by
  simp [lateralSqueeze, hn]

/-- The lateral squeeze keeps every linear coordinate that vanishes on its direction. -/
lemma map_lateralSqueeze {W : Type*} [AddCommGroup W] [Module ℝ W] {F : Type*} [FunLike F V W]
    [LinearMapClass F ℝ V W] (m : F) (hm : m n = 0) (t : ℝ) (q : V) :
    m (lateralSqueeze ℓ n χ c d t q) = m q := by
  simp [lateralSqueeze, hm]

/-- The lateral squeeze is the identity where the cut-off along or across vanishes. -/
lemma lateralSqueeze_eq_self (hc : 0 ≤ c) (hcd : c < d) {q : V} (h : χ q = 0 ∨ d ≤ |ℓ q|)
    (t : ℝ) : lateralSqueeze ℓ n χ c d t q = q := by
  rcases h with h | h
  · simp [lateralSqueeze, squeezeFun, h]
  · simp [lateralSqueeze, squeezeFun, evenCutoff_of_le_abs hc hcd h]

/-- The lateral squeeze is injective. -/
lemma injective_lateralSqueeze (hc : 0 ≤ c) (hcd : c < d) (hn : ℓ n = 1)
    (hχn : ∀ q (r : ℝ), χ (q + r • n) = χ q) (hχ : ∀ q, 0 ≤ t * χ q ∧ t * χ q < 1) :
    Injective (lateralSqueeze ℓ n χ c d t) := by
  intro p q h
  have hℓ := congrArg ℓ h
  rw [coord_lateralSqueeze hn, coord_lateralSqueeze hn] at hℓ
  set r := (squeezeFun c d (t * χ p) (ℓ p) - ℓ p) - (squeezeFun c d (t * χ q) (ℓ q) - ℓ q)
  have hqp : q = p + r • n := by
    rw [sub_smul]
    linear_combination (norm := (simp only [lateralSqueeze]; module)) -h
  have hp : χ q = χ p := hqp ▸ hχn p r
  rw [hp] at hℓ
  have hpq : ℓ p = ℓ q := (strictMono_squeezeFun hc hcd (hχ p).1 (hχ p).2).injective hℓ
  simp only [lateralSqueeze, hp, hpq] at h
  exact add_right_cancel h

/-- The lateral squeeze is an immersion. -/
lemma injective_fderiv_lateralSqueeze (hc : 0 ≤ c) (hcd : c < d) (hn : ℓ n = 1)
    (hχs : ContDiff ℝ ∞ χ) (hχn : ∀ q (r : ℝ), χ (q + r • n) = χ q)
    (hχ : ∀ q, 0 ≤ t * χ q ∧ t * χ q < 1) (q : V) :
    Injective (fderiv ℝ (lateralSqueeze ℓ n χ c d t) q) := by
  set g := lateralSqueeze ℓ n χ c d t
  have hg : Differentiable ℝ g :=
    ((contDiff_lateralSqueeze hχs c d).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  set a : V → ℝ := fun p => squeezeFun c d (t * χ p) (ℓ p) - ℓ p
  have ha : DifferentiableAt ℝ a q := by
    refine DifferentiableAt.sub ?_ ℓ.differentiableAt
    exact ((contDiff_squeezeFun c d).differentiable (by simp) _).comp q
      (((hχs.differentiable (by simp) q).const_mul t).prodMk ℓ.differentiableAt)
  refine (injective_iff_map_eq_zero (fderiv ℝ g q)).2 fun v hv => ?_
  have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ V + (fderiv ℝ a q).smulRight n) q :=
    (hasFDerivAt_id q).add (ha.hasFDerivAt.smul_const n)
  rw [hd.fderiv] at hv
  set β := -fderiv ℝ a q v
  have hvn : v = β • n := by
    simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hv
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  have hline : HasDerivAt (fun r : ℝ => ℓ (g (q + r • n)))
      (1 - t * χ q * evenCutoff c d (ℓ q) - t * χ q * (ℓ q * deriv (evenCutoff c d) (ℓ q))) 0 := by
    have e : (fun r : ℝ => ℓ (g (q + r • n))) =
        fun r => squeezeFun c d (t * χ q) (ℓ q + r) := funext fun r => by
      simp [g, coord_lateralSqueeze hn, hχn, hn]
    rw [e]
    have hk := hasDerivAt_squeezeFun c d (t * χ q) (ℓ q + 0)
    rw [add_zero] at hk
    exact HasDerivAt.comp_const_add (ℓ q) 0 (by rwa [add_zero])
  have hline' : HasDerivAt (fun r : ℝ => ℓ (g (q + r • n))) (ℓ (fderiv ℝ g q n)) 0 := by
    have hl : HasDerivAt (fun r : ℝ => q + r • n) n 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add q
    exact ℓ.hasFDerivAt.comp_hasDerivAt 0
      ((hg (q + (0 : ℝ) • n)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl |>.congr_deriv (by simp))
  have hpos := deriv_squeezeFun_pos hc hcd (hχ q).1 (hχ q).2 (ℓ q)
  rw [hline.unique hline', hd.fderiv] at hpos
  rw [hvn, map_smul] at hv
  rcases smul_eq_zero.1 hv with h | h
  · rw [hvn, h, zero_smul]
  · exact absurd (by rw [h, map_zero]) hpos.ne'

end Lateral

/-- The radial squeeze: points within `c` of the origin are multiplied by `1 - t`, points beyond
`d` are fixed. -/
def radialSqueeze [NormedSpace ℝ V] (c d t : ℝ) (q : V) : V :=
  (1 - t * evenCutoff c d ‖q‖) • q

section Radial

variable [InnerProductSpace ℝ V] {t : ℝ}

/-- The radial squeeze is smooth in its parameter and its point. -/
lemma contDiff_radialSqueeze (c d : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × V => radialSqueeze c d p.1 p.2 := by
  refine (contDiff_const.sub (contDiff_fst.mul ?_)).smul contDiff_snd
  show ContDiff ℝ ∞ fun p : ℝ × V => smoothTransition ((d ^ 2 - ‖p.2‖ ^ 2) / (d ^ 2 - c ^ 2))
  exact smoothTransition.contDiff.comp
    (((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd))).div_const _)

/-- The norm after a radial squeeze is the squeeze of the norm. -/
lemma norm_radialSqueeze (ht0 : 0 ≤ t) (ht : t ≤ 1) (q : V) :
    ‖radialSqueeze c d t q‖ = squeezeFun c d t ‖q‖ := by
  have h2 := (evenCutoff_mem c d ‖q‖).2
  have h1 := (evenCutoff_mem c d ‖q‖).1
  rw [radialSqueeze, norm_smul, Real.norm_of_nonneg (by nlinarith), squeezeFun, mul_comm]

/-- The radial squeeze fixes the points beyond `d`. -/
lemma radialSqueeze_eq_self (hc : 0 ≤ c) (hcd : c < d) {q : V} (h : d ≤ ‖q‖) (t : ℝ) :
    radialSqueeze c d t q = q := by
  simp [radialSqueeze, evenCutoff_of_le_abs hc hcd (x := ‖q‖) (by simpa using h)]

/-- The radial squeeze is injective. -/
lemma injective_radialSqueeze (hc : 0 ≤ c) (hcd : c < d) (ht0 : 0 ≤ t) (ht : t < 1) :
    Injective (radialSqueeze (V := V) c d t) := by
  intro p q h
  have hn := congrArg norm h
  rw [norm_radialSqueeze ht0 ht.le, norm_radialSqueeze ht0 ht.le] at hn
  have hpq : ‖p‖ = ‖q‖ := (strictMono_squeezeFun hc hcd ht0 ht).injective hn
  simp only [radialSqueeze, hpq] at h
  exact smul_right_injective V (by nlinarith [(evenCutoff_mem c d ‖q‖).2]) h

/-- The radial squeeze is an immersion. -/
lemma injective_fderiv_radialSqueeze (hc : 0 ≤ c) (hcd : c < d) (ht0 : 0 ≤ t) (ht : t < 1)
    (q : V) : Injective (fderiv ℝ (radialSqueeze (V := V) c d t) q) := by
  set m : V → ℝ := fun p => 1 - t * evenCutoff c d ‖p‖
  have hm : DifferentiableAt ℝ m q :=
    (contDiff_const.sub (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)))
      : ContDiff ℝ 1 m).differentiable one_ne_zero q
  have hd : HasFDerivAt (radialSqueeze (V := V) c d t)
      (m q • ContinuousLinearMap.id ℝ V + (fderiv ℝ m q).smulRight q) q :=
    hm.hasFDerivAt.smul (hasFDerivAt_id q)
  have hmq : 0 < m q := by
    have := (evenCutoff_mem c d ‖q‖).2
    show 0 < 1 - t * evenCutoff c d ‖q‖
    nlinarith
  refine (injective_iff_map_eq_zero (fderiv ℝ _ q)).2 fun v hv => ?_
  rw [hd.fderiv] at hv
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at hv
  by_cases hq : q = 0
  · simpa [hq, smul_eq_zero, (show m 0 ≠ 0 from hq ▸ hmq.ne')] using hv
  have hv' : v = (-fderiv ℝ m q v / m q) • q := by
    calc v = (m q)⁻¹ • (m q • v) := by rw [inv_smul_smul₀ hmq.ne']
      _ = (m q)⁻¹ • -(fderiv ℝ m q v • q) := by rw [eq_neg_of_add_eq_zero_left hv]
      _ = (-fderiv ℝ m q v / m q) • q := by
        rw [← neg_smul, smul_smul, div_eq_inv_mul]
  set r := ‖q‖
  have hr : 0 < r := norm_pos_iff.2 hq
  have hline : HasDerivAt (fun x : ℝ => m (x • q) * x)
      (fderiv ℝ m q q + m q) 1 := by
    have hl : HasDerivAt (fun x : ℝ => x • q) q 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
    have := (hm.hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (by simp)).mul (hasDerivAt_id (1 : ℝ))
    exact this.congr_deriv (by simp)
  have hline' : HasDerivAt (fun x : ℝ => m (x • q) * x)
      (1 - t * evenCutoff c d r - t * (r * deriv (evenCutoff c d) r)) 1 := by
    have hs : HasDerivAt (fun x : ℝ => x * r) r 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const r
    have := (hasDerivAt_squeezeFun c d t r).comp_of_eq 1 hs (by simp)
    refine ((this.div_const r).congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [m, r, comp_apply, squeezeFun, norm_smul, Real.norm_of_nonneg hx.le]
    field_simp
  have hpos := deriv_squeezeFun_pos hc hcd ht0 ht r
  rw [hline'.unique hline] at hpos
  rw [hv', map_smul, smul_smul, ← add_smul, smul_eq_mul] at hv
  rcases smul_eq_zero.1 hv with h | h
  · have hz : (-fderiv ℝ m q v / m q) * (fderiv ℝ m q q + m q) = 0 := by rw [← h]; ring
    rw [hv', (mul_eq_zero.1 hz).resolve_right hpos.ne', zero_smul]
  · exact absurd h hq

end Radial

end Canon.Skein
