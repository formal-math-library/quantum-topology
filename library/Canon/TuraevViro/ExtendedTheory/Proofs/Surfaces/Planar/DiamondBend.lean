/-
Deviations from chords damped inside diamonds.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.Diamonds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Bends inside diamonds

A deviation from the chord between two points, vanishing at both, is spread over the diamond of
width `δ` about the chord along the rays from the apexes, damped quadratically towards them.
It vanishes outside the open diamond, is as Lipschitz as the deviation up to the factor `8 / δ`
and is of class `C¹` on each half of the diamond when the deviation is.

## Main definitions

* `TuraevViro.Surfaces.diamondBend`: the bend.

## Main results

* `TuraevViro.Surfaces.norm_diamondBend_sub_le`: it is Lipschitz.
* `TuraevViro.Surfaces.contDiffOn_diamondBend`: it is of class `C¹` on the halves.
-/

open Set Filter Asymptotics
open scoped Topology

noncomputable section

namespace TuraevViro.Surfaces

/-- The nearest point of the unit interval. -/
def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)

theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem unitClamp_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : unitClamp x = x := by
  simp [unitClamp, hx.1, hx.2]

theorem abs_unitClamp_sub_le (x y : ℝ) : |unitClamp x - unitClamp y| ≤ |x - y| :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le le_rfl (by simp))))

/-- The clamped quotients by two positive numbers are as far apart as the numbers allow. -/
theorem abs_unitClamp_div_sub_le {σ τ y : ℝ} (hσ : 0 < σ) (hle : σ ≤ τ) :
    |unitClamp (y / τ) - unitClamp (y / σ)| ≤ (τ - σ) / σ := by
  have hτ : 0 < τ := hσ.trans_le hle
  have hr : 0 ≤ (τ - σ) / σ := div_nonneg (sub_nonneg.2 hle) hσ.le
  rcases le_or_gt y 0 with hy | hy
  · simp [unitClamp, div_nonpos_of_nonpos_of_nonneg hy hσ.le,
      div_nonpos_of_nonpos_of_nonneg hy hτ.le, hr]
  rcases le_or_gt τ y with hy' | hy'
  · simp [unitClamp, (one_le_div hτ).2 hy', (one_le_div hσ).2 (hle.trans hy'), hr]
  refine (abs_unitClamp_sub_le _ _).trans ?_
  rw [abs_of_nonpos (sub_nonpos.2 (div_le_div_of_nonneg_left hy.le hσ hle))]
  calc -(y / τ - y / σ) = y / τ * ((τ - σ) / σ) := by field_simp; ring
    _ ≤ 1 * ((τ - σ) / σ) := mul_le_mul_of_nonneg_right ((div_le_one hτ).2 hy'.le) hr
    _ = _ := one_mul _

/-- A deviation damped quadratically towards a point is Lipschitz. -/
theorem norm_sq_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {e : ℝ → E} {K : ℝ} (hK : 0 ≤ K) (h0 : e 0 = 0)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖e s - e t‖ ≤ K * |s - t|) {σ τ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    ‖σ ^ 2 • e (unitClamp (x / σ)) - τ ^ 2 • e (unitClamp (y / τ))‖ ≤
      K * (3 * |σ - τ| + |x - y|) := by
  have hb : ∀ u, ‖e (unitClamp u)‖ ≤ K := fun u => by
    have h := he _ (unitClamp_mem u) 0 (left_mem_Icc.2 zero_le_one)
    rw [h0, sub_zero, sub_zero, abs_of_nonneg (unitClamp_mem u).1] at h
    exact h.trans (mul_le_of_le_one_right hK (unitClamp_mem u).2)
  wlog hle : σ ≤ τ generalizing σ τ x y
  · rw [norm_sub_rev, abs_sub_comm σ, abs_sub_comm x]
    exact this hτ hσ y x (le_of_not_ge hle)
  rw [abs_sub_comm σ, abs_of_nonneg (sub_nonneg.2 hle)]
  rcases hσ.1.eq_or_lt with h | h
  · subst h
    rw [zero_pow two_ne_zero, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg τ)]
    nlinarith [mul_le_mul_of_nonneg_left (hb (y / τ)) (sq_nonneg τ),
      mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hK hτ.1), mul_nonneg hK (abs_nonneg (x - y)),
      mul_nonneg hK hτ.1]
  rw [show σ ^ 2 • e (unitClamp (x / σ)) - τ ^ 2 • e (unitClamp (y / τ)) =
    σ ^ 2 • (e (unitClamp (x / σ)) - e (unitClamp (y / τ))) -
      (τ ^ 2 - σ ^ 2) • e (unitClamp (y / τ)) by simp only [smul_sub, sub_smul]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg σ),
    abs_of_nonneg (show 0 ≤ τ ^ 2 - σ ^ 2 by nlinarith)]
  have h₁ : σ * |unitClamp (x / σ) - unitClamp (y / τ)| ≤ |x - y| + (τ - σ) := by
    have ha : |unitClamp (x / σ) - unitClamp (y / σ)| ≤ |x - y| / σ :=
      (abs_unitClamp_sub_le _ _).trans (by rw [← sub_div, abs_div, abs_of_pos h])
    have hc := abs_unitClamp_div_sub_le (y := y) h hle
    rw [abs_sub_comm] at hc
    refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ (unitClamp (y / σ)) _).trans
      (add_le_add ha hc)) h.le).trans_eq ?_
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left (he _ (unitClamp_mem (x / σ)) _ (unitClamp_mem (y / τ)))
      (sq_nonneg σ), mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK h.le),
    mul_le_mul_of_nonneg_left (hb (y / τ)) (show 0 ≤ τ ^ 2 - σ ^ 2 by nlinarith),
    mul_le_mul_of_nonneg_left hσ.2 (mul_nonneg hK (add_nonneg (abs_nonneg (x - y))
      (sub_nonneg.2 hle))),
    mul_le_mul_of_nonneg_left (show τ + σ ≤ 2 by linarith [hσ.2, hτ.2])
      (mul_nonneg hK (sub_nonneg.2 hle))]

/-- A function damped quadratically where a variable bounded by the damping is divided by it is of
class `C¹`. -/
theorem contDiffOn_sq_smul_div {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ x : E → ℝ} {e : ℝ → F} {s : Set E}
    (hσ : ContDiff ℝ 1 σ) (hx : ContDiff ℝ 1 x) (he : ContDiff ℝ 1 e)
    (hbd : ∀ z ∈ s, 0 ≤ x z ∧ x z ≤ σ z) :
    ContDiffOn ℝ 1 (fun z => σ z ^ 2 • e (x z / σ z)) s := by
  set q := fun z => x z / σ z
  set D : E → E →L[ℝ] F := fun z => σ z • ((fderiv ℝ σ z).smulRight ((2 : ℝ) • e (q z)) +
    (fderiv ℝ x z - q z • fderiv ℝ σ z).smulRight (deriv e (q z)))
  have hq : ∀ z ∈ s, q z ∈ Icc (0 : ℝ) 1 := fun z hz => by
    obtain ⟨h0, h1⟩ := hbd z hz
    exact ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he.continuous.continuousOn
    (s := Icc (0 : ℝ) 1)
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  have hσd : ∀ z, HasFDerivAt σ (fderiv ℝ σ z) z := fun z =>
    ((hσ.differentiable one_ne_zero) z).hasFDerivAt
  have hxd : ∀ z, HasFDerivAt x (fderiv ℝ x z) z := fun z =>
    ((hx.differentiable one_ne_zero) z).hasFDerivAt
  -- the derivative
  have hder : ∀ z ∈ s, HasFDerivWithinAt (fun z => σ z ^ 2 • e (q z)) (D z) s z := by
    intro z hz
    by_cases h0 : σ z = 0
    · rw [show D z = 0 by simp [D, h0]]
      refine .of_isLittleO ?_
      simp only [h0, zero_pow two_ne_zero, zero_smul, sub_zero, zero_apply]
      have h1 : (fun w => σ w) =O[𝓝[s] z] fun w => w - z := by
        simpa [h0] using (hσd z).hasFDerivWithinAt.isBigO_sub (s := s)
      have h2 : Tendsto (fun w => σ w) (𝓝[s] z) (𝓝 0) :=
        h0 ▸ (hσ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have h3 : (fun w => σ w ^ 2 • e (q w)) =O[𝓝[s] z] fun w => σ w * σ w := by
        refine IsBigO.of_bound C (eventually_mem_nhdsWithin.mono fun w hw => ?_)
        rw [norm_smul, ← sq, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _ (hq w hw)) (norm_nonneg _)
      exact (h3.trans_isLittleO (((isLittleO_one_iff ℝ).2 h2).mul_isBigO h1.norm_right |>.congr_right
        fun w => one_mul _)).of_norm_right
    · have hqd : HasFDerivAt q ((σ z)⁻¹ • (fderiv ℝ x z - q z • fderiv ℝ σ z)) z := by
        have h := (hxd z).mul ((hasDerivAt_inv h0).comp_hasFDerivAt z (hσd z))
        refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        · ext v
          simp [q]
          field_simp
          ring
        · simp [q, div_eq_mul_inv]
      have h := HasFDerivAt.fun_smul (HasFDerivAt.pow (hσd z) 2)
        (((he.differentiable one_ne_zero) (q z)).hasFDerivAt.comp z hqd)
      refine (h.congr_fderiv ?_).hasFDerivWithinAt
      ext v
      simp [D, smul_smul]
      match_scalars <;> field_simp [q]
  -- its continuity
  have hcont : ContinuousOn D s := by
    intro z hz
    have hA := (hσ.continuous_fderiv one_ne_zero).continuousAt.continuousWithinAt (s := s) (x := z)
    have hB := (hx.continuous_fderiv one_ne_zero).continuousAt.continuousWithinAt (s := s) (x := z)
    by_cases h0 : σ z = 0
    · rw [ContinuousWithinAt, show D z = 0 by simp [D, h0]]
      refine squeeze_zero_norm' (a := fun w => |σ w| * (‖fderiv ℝ σ w‖ * (2 * C) +
        (‖fderiv ℝ x w‖ + ‖fderiv ℝ σ w‖) * C')) (eventually_mem_nhdsWithin.mono fun w hw => ?_) ?_
      · show ‖σ w • _‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
        · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_two]
          gcongr
          exact hC _ (hq w hw)
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) (hC' _ (hq w hw))
            (norm_nonneg _) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq w hw).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hq w hw).2
      · have h2 : Tendsto (fun w => |σ w|) (𝓝[s] z) (𝓝 0) := by
          simpa [h0] using (hσ.continuous.abs.continuousAt (x := z)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := s))
        simpa using h2.mul ((hA.norm.tendsto.mul_const (2 * C)).add
          ((hB.norm.tendsto.add hA.norm.tendsto).mul_const C'))
    · have hqc : ContinuousWithinAt q s z :=
        (hx.continuous.continuousAt.div hσ.continuous.continuousAt h0).continuousWithinAt
      have hR : ∀ {A : E → E →L[ℝ] ℝ} {b : E → F}, ContinuousWithinAt A s z →
          ContinuousWithinAt b s z → ContinuousWithinAt (fun w => (A w).smulRight (b w)) s z :=
        fun hA hb => (ContinuousLinearMap.smulRightL ℝ E F).continuous₂.continuousAt
          |>.comp_continuousWithinAt (hA.prodMk hb)
      exact hσ.continuous.continuousAt.continuousWithinAt.smul ((hR hA
        ((he.continuous.continuousAt.comp_continuousWithinAt hqc).const_smul (2 : ℝ))).add
        (hR (hB.sub (hqc.smul hA))
          ((he.continuous_deriv le_rfl).continuousAt.comp_continuousWithinAt hqc)))
  intro z hz
  rw [show ((1 : WithTop ℕ∞)) = 0 + 1 from (zero_add _).symm,
    contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)]
  refine ⟨s, by rw [insert_eq_of_mem hz]; exact self_mem_nhdsWithin, fun h => absurd h (by simp),
    D, hder, ?_⟩
  exact (contDiffOn_zero.2 hcont) z hz

/-- A deviation `e` from the chord from `P` to `Q`, damped quadratically towards the apexes of
the diamond of width `δ` and carried along the rays from the apexes. -/
def diamondBend (δ : ℝ) (P Q : ℂ) (e : ℝ → ℂ) (z : ℂ) : ℂ :=
  max 0 (1 - 2 * |chordIm P Q z| / δ) ^ 2 •
    e (unitClamp ((chordRe P Q z - |chordIm P Q z| / δ) / max 0 (1 - 2 * |chordIm P Q z| / δ)))

section

variable {δ : ℝ} (hδ : 0 < δ) {P Q : ℂ} {e : ℝ → ℂ}

/-- On the chord the bend is the deviation. -/
theorem diamondBend_segment (hne : P ≠ Q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    diamondBend δ P Q e ((1 - s) • P + s • Q) = e s := by
  have h : (1 - s) • P + s • Q = chordPoint P Q s 0 := by
    simp [chordPoint, Complex.real_smul]; ring
  rw [diamondBend, h]
  simp [chordRe_chordPoint hne, chordIm_chordPoint hne, unitClamp_of_mem hs]

include hδ in
/-- The bend is carried by the open diamond. -/
theorem mem_openDiamond_of_diamondBend_ne_zero (h0 : e 0 = 0) (h1 : e 1 = 0) {z : ℂ}
    (hz : diamondBend δ P Q e z ≠ 0) : z ∈ openDiamond P Q δ := by
  set σ := max 0 (1 - 2 * |chordIm P Q z| / δ) with hσdef
  set x := chordRe P Q z - |chordIm P Q z| / δ with hxdef
  have hz' : σ ^ 2 • e (unitClamp (x / σ)) ≠ 0 := hz
  have hσ : 0 < σ := (le_max_left _ _).lt_of_ne fun h => hz' (by
    rw [show σ = 0 from h.symm]; simp)
  have hx0 : 0 < x := by
    by_contra h
    rw [unitClamp, min_eq_left (le_trans (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hσ.le)
      zero_le_one), max_eq_left (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hσ.le), h0,
      smul_zero] at hz'
    exact hz' rfl
  have hx1 : x < σ := by
    by_contra h
    rw [unitClamp, min_eq_right ((one_le_div hσ).2 (not_lt.1 h)), max_eq_right zero_le_one, h1,
      smul_zero] at hz'
    exact hz' rfl
  have hσe : σ = 1 - 2 * |chordIm P Q z| / δ :=
    (max_choice _ _).resolve_left fun h => hσ.ne' h
  rw [hσe, hxdef] at hx1
  rw [hxdef, sub_pos, div_lt_iff₀ hδ] at hx0
  refine ⟨by linarith, ?_⟩
  have h : |chordIm P Q z| / δ < 1 - chordRe P Q z := by
    have : 2 * |chordIm P Q z| / δ = 2 * (|chordIm P Q z| / δ) := mul_div_assoc _ _ _
    linarith
  rw [div_lt_iff₀ hδ] at h
  linarith

include hδ in
/-- The bend is Lipschitz. -/
theorem norm_diamondBend_sub_le (hne : P ≠ Q) (hδ1 : δ ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ) (h0 : e 0 = 0)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖e s - e t‖ ≤ κ * ‖Q - P‖ * |s - t|)
    (z w : ℂ) : ‖diamondBend δ P Q e z - diamondBend δ P Q e w‖ ≤ 8 * κ / δ * ‖z - w‖ := by
  have hI : ∀ z, max 0 (1 - 2 * |chordIm P Q z| / δ) ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  refine (norm_sq_smul_sub_le (mul_nonneg hκ (norm_nonneg _)) h0 he (hI z) (hI w) _ _).trans ?_
  have hd : 0 < ‖Q - P‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hu : |chordRe P Q z - chordRe P Q w| ≤ ‖z - w‖ / ‖Q - P‖ := by
    rw [chordRe_apply, chordRe_apply, ← Complex.sub_re, ← sub_div, sub_sub_sub_cancel_right,
      ← norm_div]
    exact Complex.abs_re_le_norm _
  have hv : |(|chordIm P Q z| / δ) - |chordIm P Q w| / δ| ≤ ‖z - w‖ / ‖Q - P‖ / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hδ.le
    rw [chordIm_apply, chordIm_apply, ← Complex.sub_im, ← sub_div, sub_sub_sub_cancel_right,
      ← norm_div]
    exact Complex.abs_im_le_norm _
  set L := ‖z - w‖ / ‖Q - P‖
  have hσ : |max 0 (1 - 2 * |chordIm P Q z| / δ) - max 0 (1 - 2 * |chordIm P Q w| / δ)| ≤
      2 * (L / δ) := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [sub_sub_sub_cancel_left, abs_sub_comm, mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul,
      abs_two]
    exact mul_le_mul_of_nonneg_left hv two_pos.le
  have hx : |chordRe P Q z - |chordIm P Q z| / δ - (chordRe P Q w - |chordIm P Q w| / δ)| ≤
      L + L / δ := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hu hv)
  have hL : L ≤ L / δ := le_div_self (by positivity) hδ hδ1
  calc κ * ‖Q - P‖ * _ ≤ κ * ‖Q - P‖ * (8 * (L / δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by simp only [L]; field_simp

include hδ in
/-- On each half of the diamond the bend is of class `C¹`. -/
theorem contDiffOn_diamondBend (he : ContDiff ℝ 1 e) (h : Bool) :
    ContDiffOn ℝ 1 (diamondBend δ P Q e) (halfDiamond P Q δ h) := by
  have hcoord : ∀ L : ℂ →ᵃ[ℝ] ℝ, ContDiff ℝ 1 L := fun L =>
    by
    rw [L.decomp]
    exact L.linear.toContinuousLinearMap.contDiff.add contDiff_const
  have hbd : ∀ z ∈ halfDiamond P Q δ h, 0 ≤ chordRe P Q z - sideSign h * chordIm P Q z / δ ∧
      chordRe P Q z - sideSign h * chordIm P Q z / δ ≤
        1 - 2 * (sideSign h * chordIm P Q z) / δ := fun z hz => by
    obtain ⟨-, h1, h2⟩ := mem_halfDiamond_iff.1 hz
    have h1' : sideSign h * chordIm P Q z / δ ≤ chordRe P Q z := (div_le_iff₀ hδ).2 (by linarith)
    have h2' : sideSign h * chordIm P Q z / δ ≤ 1 - chordRe P Q z :=
      (div_le_iff₀ hδ).2 (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [mul_div_assoc 2]
    linarith
  refine ContDiffOn.congr (contDiffOn_sq_smul_div
    (σ := fun z => 1 - 2 * (sideSign h * chordIm P Q z) / δ)
    (x := fun z => chordRe P Q z - sideSign h * chordIm P Q z / δ)
    (contDiff_const.sub ((contDiff_const.mul (contDiff_const.mul (hcoord _))).div_const _))
    ((hcoord _).sub ((contDiff_const.mul (hcoord _)).div_const _)) he hbd) fun z hz => ?_
  obtain ⟨h0, h1⟩ := hbd z hz
  rw [diamondBend, abs_chordIm_of_mem hz, max_eq_right (h0.trans h1), unitClamp_of_mem
    ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1)⟩]

end

end TuraevViro.Surfaces
