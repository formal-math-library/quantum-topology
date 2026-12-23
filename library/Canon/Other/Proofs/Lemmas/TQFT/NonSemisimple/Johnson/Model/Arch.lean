import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Module

/-!
# Arches over two legs

An arch joins the starting height on one leg to the ending height on another: it runs up the first
leg, changes over to the second close below its top and runs down that. A leg is given as a point
of space for each height.

## Main definitions

* `Canon.JohnsonModel.arch`: the arch over two legs.
* `Canon.JohnsonModel.leftField`: the normal to the left in the plane of the drawing.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.JohnsonModel

/-- The square root of the drop below the top, negative before it. -/
def archParam (H a b t : ℝ) : ℝ := (t - 1) * √(H - a) + t * √(H - b)

/-- The height along an arch. -/
def archHeight (H a b t : ℝ) : ℝ := H - archParam H a b t ^ 2

/-- The share of the second leg, changing over where the parameter is less than `w`. -/
def changeover (w p : ℝ) : ℝ := smoothTransition (1 / 2 + p / (2 * w))

/-- The arch over the legs `f` and `f'` with top `H`, from height `a` to height `b`. -/
def arch (f f' : ℝ → EuclideanSpace ℝ (Fin 3)) (w H a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - changeover w (archParam H a b t)) • f (archHeight H a b t) +
    changeover w (archParam H a b t) • f' (archHeight H a b t)

/-- The normal to the left of a vector, seen in the plane of the drawing. -/
def leftField (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-v 1, v 0, 0]

variable {f f' : ℝ → EuclideanSpace ℝ (Fin 3)} {w H a b t u : ℝ}

lemma contDiff_arch (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') :
    ContDiff ℝ ∞ (arch f f' w H a b) := by
  have hp : ContDiff ℝ ∞ (archParam H a b) :=
    ((contDiff_id.sub contDiff_const).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hS : ContDiff ℝ ∞ fun t => changeover w (archParam H a b t) :=
    smoothTransition.contDiff.comp (contDiff_const.add (hp.div_const _))
  exact ((contDiff_const.sub hS).smul (hf.comp (contDiff_const.sub (hp.pow 2)))).add
    (hS.smul (hf'.comp (contDiff_const.sub (hp.pow 2))))

lemma archParam_zero : archParam H a b 0 = -√(H - a) := by simp [archParam]

lemma archParam_one : archParam H a b 1 = √(H - b) := by simp [archParam]

lemma archHeight_zero (ha : a ≤ H) : archHeight H a b 0 = a := by
  simp [archHeight, archParam_zero, Real.sq_sqrt (sub_nonneg.2 ha)]

lemma archHeight_one (hb : b ≤ H) : archHeight H a b 1 = b := by
  simp [archHeight, archParam_one, Real.sq_sqrt (sub_nonneg.2 hb)]

lemma strictMono_archParam (hb : b < H) : StrictMono (archParam H a b) := fun x y hxy => by
  have h := mul_pos (sub_pos.2 hxy)
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (H - a)) (Real.sqrt_pos.2 (sub_pos.2 hb)))
  simp only [archParam]
  nlinarith

lemma archHeight_le : archHeight H a b t ≤ H := by
  unfold archHeight
  nlinarith [sq_nonneg (archParam H a b t)]

/-- An arch stays above the lower of its two ends. -/
lemma min_le_archHeight (ha : a ≤ H) (hb : b < H) (ht : t ∈ Icc (0 : ℝ) 1) :
    min a b ≤ archHeight H a b t := by
  have h0 := (strictMono_archParam (a := a) hb).monotone ht.1
  have h1 := (strictMono_archParam (a := a) hb).monotone ht.2
  rw [archParam_zero] at h0
  rw [archParam_one] at h1
  unfold archHeight
  rcases le_total (archParam H a b t) 0 with hp | hp
  · have : archParam H a b t ^ 2 ≤ H - a :=
      (neg_sq _).symm.trans_le ((Real.le_sqrt (by linarith) (by linarith)).1 (by linarith))
    linarith [min_le_left a b]
  · have : archParam H a b t ^ 2 ≤ H - b := (Real.le_sqrt hp (by linarith)).1 h1
    linarith [min_le_right a b]

/-- Between its ends an arch is strictly above the lower of them. -/
lemma lt_archHeight (hb : b < H) (ht : t ∈ Ioo (0 : ℝ) 1) :
    min a b < archHeight H a b t := by
  have h0 := strictMono_archParam (a := a) hb ht.1
  have h1 := strictMono_archParam (a := a) hb ht.2
  rw [archParam_zero] at h0
  rw [archParam_one] at h1
  unfold archHeight
  rcases le_total (archParam H a b t) 0 with hp | hp
  · have : archParam H a b t ^ 2 < H - a :=
      (neg_sq _).symm.trans_lt ((Real.lt_sqrt (by linarith)).1 (by linarith))
    linarith [min_le_left a b]
  · have : archParam H a b t ^ 2 < H - b := (Real.lt_sqrt hp).1 h1
    linarith [min_le_right a b]

lemma changeover_nonneg (w p : ℝ) : 0 ≤ changeover w p := smoothTransition.nonneg _

lemma changeover_le_one (w p : ℝ) : changeover w p ≤ 1 := smoothTransition.le_one _

lemma changeover_of_le (hw : 0 < w) {p : ℝ} (hp : p ≤ -w) : changeover w p = 0 :=
  smoothTransition.zero_of_nonpos (by
    have : p / (2 * w) ≤ -(1 / 2) := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith)

lemma changeover_of_ge (hw : 0 < w) {p : ℝ} (hp : w ≤ p) : changeover w p = 1 :=
  smoothTransition.one_of_one_le (by
    have : 1 / 2 ≤ p / (2 * w) := (le_div_iff₀ (by linarith)).2 (by linarith)
    linarith)

/-- The first leg has more than half on the way up, the second on the way down. -/
lemma changeover_lt_half (hw : 0 < w) {p : ℝ} (hp : p < 0) : changeover w p < 1 / 2 :=
  smoothTransition_lt_half (by linarith [div_neg_of_neg_of_pos hp (show (0 : ℝ) < 2 * w by
    linarith)])

lemma half_le_changeover (hw : 0 < w) {p : ℝ} (hp : 0 ≤ p) : 1 / 2 ≤ changeover w p := by
  rw [← smoothTransition_half]
  exact smoothTransition.monotone (by linarith [div_nonneg hp (show (0 : ℝ) ≤ 2 * w by linarith)])

lemma arch_apply_one (h1 : ∀ h, f h 1 = h) (h1' : ∀ h, f' h 1 = h) :
    arch f f' w H a b t 1 = archHeight H a b t := by
  simp [arch, h1, h1']
  ring

/-- Where the arch changes over it is close below its top. -/
lemma arch_eq_or_lt (hw : 0 < w) :
    arch f f' w H a b t = f (archHeight H a b t) ∨ arch f f' w H a b t = f' (archHeight H a b t) ∨
      H - w ^ 2 < archHeight H a b t := by
  rcases le_or_gt (archParam H a b t) (-w) with h | h
  · left
    simp [arch, changeover_of_le hw h]
  rcases le_or_gt w (archParam H a b t) with h' | h'
  · right; left
    simp [arch, changeover_of_ge hw h']
  · right; right
    have := sq_lt_sq' h h'
    unfold archHeight
    linarith

lemma arch_zero (hw : 0 < w) (ha : w ^ 2 ≤ H - a) : arch f f' w H a b 0 = f a := by
  have h : archParam H a b 0 ≤ -w := by
    rw [archParam_zero, neg_le_neg_iff]
    exact Real.le_sqrt_of_sq_le ha
  simp [arch, changeover_of_le hw h, archHeight_zero (by nlinarith : a ≤ H)]

lemma arch_one (hw : 0 < w) (hb : w ^ 2 ≤ H - b) : arch f f' w H a b 1 = f' b := by
  have h : w ≤ archParam H a b 1 := by
    rw [archParam_one]
    exact Real.le_sqrt_of_sq_le hb
  simp [arch, changeover_of_ge hw h, archHeight_one (by nlinarith : b ≤ H)]

/-- An arch over legs apart in the first coordinate passes each point once. -/
lemma arch_injective (hw : 0 < w) (hb : b < H) (h1 : ∀ h, f h 1 = h) (h1' : ∀ h, f' h 1 = h)
    (hne : f (archHeight H a b t) 0 ≠ f' (archHeight H a b t) 0)
    (he : arch f f' w H a b t = arch f f' w H a b u) : t = u := by
  have hh : archHeight H a b t = archHeight H a b u := by
    simpa [arch_apply_one h1 h1'] using congrArg (fun q => q 1) he
  have hS : changeover w (archParam H a b t) = changeover w (archParam H a b u) := by
    have h := congrArg (fun q => q 0) he
    simp only [arch, ← hh, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (by linear_combination h)
  refine (strictMono_archParam (a := a) hb).injective ?_
  have hp : archParam H a b t ^ 2 = archParam H a b u ^ 2 := by
    unfold archHeight at hh
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h | h
  · exact h
  · rcases lt_trichotomy (archParam H a b u) 0 with hu | hu | hu
    · linarith [changeover_lt_half hw hu, half_le_changeover hw
        (show 0 ≤ archParam H a b t by linarith)]
    · rw [h, hu, neg_zero]
    · linarith [changeover_lt_half hw (show archParam H a b t < 0 by linarith),
        half_le_changeover hw hu.le]

lemma hasDerivAt_arch (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') :
    HasDerivAt (arch f f' w H a b)
      ((deriv smoothTransition (1 / 2 + archParam H a b t / (2 * w)) *
          ((√(H - a) + √(H - b)) / (2 * w))) • (f' (archHeight H a b t) - f (archHeight H a b t)) +
        (-2 * archParam H a b t * (√(H - a) + √(H - b))) •
          ((1 - changeover w (archParam H a b t)) • deriv f (archHeight H a b t) +
            changeover w (archParam H a b t) • deriv f' (archHeight H a b t))) t := by
  have hp : HasDerivAt (archParam H a b) (√(H - a) + √(H - b)) t := by
    refine ((((hasDerivAt_id t).sub_const 1).mul_const (√(H - a))).add
      ((hasDerivAt_id t).mul_const (√(H - b)))).congr_deriv ?_
    ring
  have hh : HasDerivAt (archHeight H a b)
      (-2 * archParam H a b t * (√(H - a) + √(H - b))) t := by
    refine ((hp.pow 2).const_sub H).congr_deriv ?_
    ring
  have hS : HasDerivAt (fun t => changeover w (archParam H a b t))
      (deriv smoothTransition (1 / 2 + archParam H a b t / (2 * w)) *
        ((√(H - a) + √(H - b)) / (2 * w))) t :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
      ((hp.div_const _).const_add _)
  have hc : ∀ {k : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ k →
      HasDerivAt (fun t => k (archHeight H a b t))
        ((-2 * archParam H a b t * (√(H - a) + √(H - b))) • deriv k (archHeight H a b t)) t :=
    fun hk => ((hk.differentiable (by simp) _).hasDerivAt).scomp t hh
  refine (((hS.const_sub 1).smul (hc hf)).add (hS.smul (hc hf'))).congr_deriv ?_
  module

/-- The velocity at the start. -/
lemma deriv_arch_zero (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (hw : 0 < w)
    (ha : w ^ 2 ≤ H - a) :
    deriv (arch f f' w H a b) 0 = (2 * √(H - a) * (√(H - a) + √(H - b))) • deriv f a := by
  have h : archParam H a b 0 ≤ -w := by
    rw [archParam_zero, neg_le_neg_iff]
    exact Real.le_sqrt_of_sq_le ha
  have hz : 1 / 2 + archParam H a b 0 / (2 * w) ≤ 0 := by
    have : archParam H a b 0 / (2 * w) ≤ -(1 / 2) :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith
  rw [(hasDerivAt_arch hf hf').deriv, deriv_smoothTransition_eq_zero (.inl hz),
    changeover_of_le hw h, archHeight_zero (by nlinarith : a ≤ H), archParam_zero]
  module

/-- The velocity at the end. -/
lemma deriv_arch_one (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (hw : 0 < w)
    (hb : w ^ 2 ≤ H - b) :
    deriv (arch f f' w H a b) 1 = (-(2 * √(H - b) * (√(H - a) + √(H - b)))) • deriv f' b := by
  have h : w ≤ archParam H a b 1 := by
    rw [archParam_one]
    exact Real.le_sqrt_of_sq_le hb
  have hz : 1 ≤ 1 / 2 + archParam H a b 1 / (2 * w) := by
    have : 1 / 2 ≤ archParam H a b 1 / (2 * w) := (le_div_iff₀ (by linarith)).2 (by linarith)
    linarith
  rw [(hasDerivAt_arch hf hf').deriv, deriv_smoothTransition_eq_zero (.inr hz),
    changeover_of_ge hw h, archHeight_one (by nlinarith : b ≤ H), archParam_one]
  module

/-- An arch over legs apart at the top moves in the plane of the drawing all the time. -/
lemma deriv_arch_planar_ne_zero (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (hw : 0 < w)
    (hb : b < H) (h1 : ∀ h, f h 1 = h) (h1' : ∀ h, f' h 1 = h) (hne : f H 0 ≠ f' H 0)
    (hd : deriv (arch f f' w H a b) t 1 = 0) : deriv (arch f f' w H a b) t 0 ≠ 0 := by
  have hs : 0 < √(H - a) + √(H - b) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (sub_pos.2 hb))
  have hderiv : ∀ {k : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ k → (∀ h, k h 1 = h) →
      ∀ h, deriv k h 1 = 1 := fun {k} hk hk1 h => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt h
      (hk.differentiable (by simp) h).hasDerivAt
    exact this.unique ((hasDerivAt_id h).congr_of_eventuallyEq (.of_forall fun x => hk1 x))
  rw [(hasDerivAt_arch hf hf').deriv] at hd ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, h1, h1', sub_self,
    mul_zero, zero_add, hderiv hf h1, hderiv hf' h1', mul_one, sub_add_cancel] at hd
  have hp : archParam H a b t = 0 := by simpa [hs.ne'] using hd
  simp only [hp, zero_div, add_zero, archHeight, zero_pow two_ne_zero, sub_zero,
    smoothTransition_hasDerivAt_half.deriv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.sub_apply, mul_zero, zero_mul]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hs.ne' (by positivity)))
    (sub_ne_zero.2 hne.symm)

end Canon.JohnsonModel

end
