import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Crossing
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Profile
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# The stages from a zigzag through its births

A stage mixes the zigzag with a cubic which crosses the middle by the ramp and by a line.  In
every stage the planar curve is regular and injective: either the horizontal coordinate increases,
or the three branches of the zigzag lie apart.  A span scales the horizontal
coordinate as a whole.  Outside two it is vertical without a line part.

## Main definitions

* `TangleGeneral.DimensionOne.ZigStage`: the numbers of a stage.
* `TangleGeneral.DimensionOne.ZigStage.across`, `height`: its two coordinates.

## Main results

* `TangleGeneral.DimensionOne.ZigStage.deriv_across_pos`: it is regular.
* `TangleGeneral.DimensionOne.ZigStage.injective`: it is injective.
* `TangleGeneral.DimensionOne.ZigStage.across_eq_of_two_le`: where it is vertical.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The numbers of a stage. -/
structure ZigStage where
  /-- The weight of the cubic. -/
  mix : ℝ
  /-- The squared critical point of the cubic. -/
  centre : ℝ
  /-- The factor of the cubic. -/
  factor : ℝ
  /-- The weight of the ramp. -/
  fade : ℝ
  /-- The slope of the line. -/
  tilt : ℝ
  /-- The factor of the horizontal coordinate. -/
  span : ℝ
  /-- The heights are admissible. -/
  isParams : IsZigParams mix centre factor
  /-- The ramp is counted positively. -/
  fade_mem : fade ∈ Icc (0 : ℝ) 1
  /-- The line does not fall. -/
  tilt_nonneg : 0 ≤ tilt
  /-- The span is at most one. -/
  span_mem : span ∈ Icc (0 : ℝ) 1
  /-- A proper mixture keeps some span. -/
  le_span : mix < 1 → 1 / 64 ≤ span
  /-- Either the middle is crossed or the cubic is well past its birth. -/
  crosses : (0 < span ∧ 0 < fade + tilt) ∨ (mix = 1 ∧ centre ≤ -(1 / 16))

namespace ZigStage

variable (Z : ZigStage)

/-- The part of the cubic in the horizontal coordinate. -/
def cross (τ : ℝ) : ℝ :=
  Z.fade * birthAcross τ + Z.tilt * τ

/-- **The horizontal coordinate.** -/
def across (τ : ℝ) : ℝ :=
  Z.span * ((1 - Z.mix) * zigAcross τ + Z.mix * Z.cross τ)

/-- **The height.** -/
def height (τ : ℝ) : ℝ :=
  zigMix Z.mix Z.centre Z.factor τ

/-- At a proper mixture the span is positive. -/
theorem span_pos (hm : Z.mix < 1) : 0 < Z.span :=
  (show (0 : ℝ) < 1 / 64 by norm_num).trans_le (Z.le_span hm)

/-- The part of the cubic does not fall. -/
theorem monotone_cross : Monotone Z.cross := fun a b h ↦ by
  have h₁ := mul_le_mul_of_nonneg_left (monotone_birthAcross h) Z.fade_mem.1
  have h₂ := mul_le_mul_of_nonneg_left h Z.tilt_nonneg
  unfold cross
  linarith

/-- The part of the cubic is differentiable. -/
theorem hasDerivAt_cross (τ : ℝ) :
    HasDerivAt Z.cross (Z.fade * deriv birthAcross τ + Z.tilt) τ :=
  (((contDiff_birthAcross.differentiable (by simp) τ).hasDerivAt.const_mul _).add
    ((hasDerivAt_id τ).const_mul _)).congr_deriv (by simp)

/-- The horizontal slope. -/
theorem hasDerivAt_across (τ : ℝ) : HasDerivAt Z.across
    (Z.span * ((1 - Z.mix) * deriv zigAcross τ +
      Z.mix * (Z.fade * deriv birthAcross τ + Z.tilt))) τ :=
  (((contDiff_zigAcross.differentiable (by simp) τ).hasDerivAt.const_mul _).add
    ((Z.hasDerivAt_cross τ).const_mul _)).const_mul _

/-- The part of the cubic rises where its slope is small. -/
theorem deriv_cross_pos {τ : ℝ} (hτ : |τ| < 5 / 4) (h : 0 < Z.fade + Z.tilt) :
    0 < Z.fade * deriv birthAcross τ + Z.tilt := by
  have hb := deriv_birthAcross_pos (τ := τ) (hτ.trans (by norm_num))
  rcases Z.fade_mem.1.eq_or_lt with hf | hf
  · rw [← hf] at h
    rw [← hf, zero_mul]
    exact h
  · linarith [mul_pos hf hb, Z.tilt_nonneg]

/-- **Where the slope of the height is small the horizontal coordinate rises**, with slope one
half on the part of the zigzag. -/
theorem deriv_across_pos {τ : ℝ} (hτ : |zigSlope Z.mix Z.centre Z.factor τ| ≤ 1 / 64)
    (hμ : |zigSlope Z.mix Z.centre Z.factor τ| ≤ (1 - Z.mix) / 2 + Z.mix / 64) :
    0 < deriv Z.across τ := by
  obtain ⟨hnear, hzig⟩ := near_of_zigSlope_le Z.isParams hμ
  rw [(Z.hasDerivAt_across τ).deriv]
  obtain ⟨hspan, hc⟩ : 0 < Z.span ∧ 0 < Z.fade + Z.tilt := by
    refine Z.crosses.resolve_right fun ⟨h₁, h₂⟩ ↦ ?_
    rw [zigSlope, h₁, sub_self, zero_mul, zero_add, one_mul] at hτ
    nlinarith [(abs_le.1 hτ).2, Z.isParams.factor.1, sq_nonneg τ]
  have hpos := Z.deriv_cross_pos hnear hc
  refine mul_pos hspan ?_
  rcases Z.isParams.mem.2.eq_or_lt with hm | hm
  · rw [hm, sub_self, zero_mul, zero_add, one_mul]
    exact hpos
  · rw [deriv_zigAcross_near (hzig hm)]
    nlinarith [mul_nonneg Z.isParams.mem.1 hpos.le]

/-- A critical parameter has small slope. -/
theorem deriv_across_pos_of_slope_eq_zero {τ : ℝ}
    (h : zigSlope Z.mix Z.centre Z.factor τ = 0) : 0 < deriv Z.across τ :=
  Z.deriv_across_pos (by simp [h]) (by
    rw [h, abs_zero]
    linarith [Z.isParams.mem.1, Z.isParams.mem.2])

/-- At a proper mixture the slope vanishes only at the two extrema. -/
theorem abs_eq_of_slope_eq_zero {τ : ℝ} (hm : Z.mix < 1)
    (h : zigSlope Z.mix Z.centre Z.factor τ = 0) : |τ| = 3 / 4 := by
  obtain ⟨-, hz⟩ := near_of_zigSlope_le Z.isParams (τ := τ) (by
    rw [h, abs_zero]; linarith [Z.isParams.mem.1, Z.isParams.mem.2])
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hz hm)
  have hs : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
  rw [zigSlope, zigHeightSlope_of_abs (by linarith), Z.isParams.centre_eq hm, hs] at h
  have hf : 0 < (1 - Z.mix) * 4 + Z.mix * (3 * Z.factor * (|τ| + 3 / 4)) :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg Z.isParams.mem.1
      (mul_nonneg (by linarith [Z.isParams.factor.1]) (by linarith)))
  have e : ((1 - Z.mix) * 4 + Z.mix * (3 * Z.factor * (|τ| + 3 / 4))) * (|τ| - 3 / 4) = 0 := by
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hf.ne')

/-- The branch of a parameter at a proper mixture. -/
theorem across_branch (hm : Z.mix < 1) (τ : ℝ) :
    (τ < -(3 / 4) → Z.across τ < Z.across (-(3 / 4))) ∧
      (|τ| < 3 / 4 → Z.across (-(3 / 4)) < Z.across τ ∧ Z.across τ < Z.across (3 / 4)) ∧
        (3 / 4 < τ → Z.across (3 / 4) < Z.across τ) := by
  have e₁ : zigAcross (3 / 4) = 1 / 4 := by
    rw [zigAcross, bend_of_half_le (τ := 3 / 4 + 3 / 4) (by norm_num), sub_self,
      bend_eq_self (τ := 0) (by norm_num)]
    norm_num
  have e₂ : zigAcross (-(3 / 4)) = -(1 / 4) := by
    rw [zigAcross, bend_of_le_neg_half (τ := -(3 / 4) - 3 / 4) (by norm_num),
      bend_eq_self (τ := -(3 / 4) + 3 / 4) (by norm_num)]
    norm_num
  have h₀ : 0 < 1 - Z.mix := by linarith
  have key : ∀ a b : ℝ, zigAcross a < zigAcross b → Z.cross a ≤ Z.cross b →
      Z.across a < Z.across b := fun a b h₁ h₂ ↦ by
    have := mul_lt_mul_of_pos_left h₁ h₀
    have := mul_le_mul_of_nonneg_left h₂ Z.isParams.mem.1
    exact mul_lt_mul_of_pos_left (by linarith) (Z.span_pos hm)
  refine ⟨fun h ↦ key _ _ (e₂ ▸ zigAcross_lt h) (Z.monotone_cross h.le), fun h ↦ ?_,
    fun h ↦ key _ _ (e₁ ▸ lt_zigAcross h) (Z.monotone_cross h.le)⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  obtain ⟨h₃, h₄⟩ := abs_lt.1 (abs_zigAcross_lt h)
  exact ⟨key _ _ (e₂ ▸ h₃) (Z.monotone_cross h₁.le), key _ _ (e₁ ▸ h₄) (Z.monotone_cross h₂.le)⟩

/-- **A stage is injective.** -/
theorem injective {a b : ℝ} (hX : Z.across a = Z.across b) (hg : Z.height a = Z.height b) :
    a = b := by
  wlog hab : a < b generalizing a b
  · rcases lt_or_eq_of_le (not_lt.1 hab) with h | h
    · exact (this hX.symm hg.symm h).symm
    · exact h.symm
  exfalso
  obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_zero hab
    (fun x _ ↦ (hasDerivAt_zigMix Z.mix Z.centre Z.factor x).continuousAt.continuousWithinAt)
    hg (fun x _ ↦ hasDerivAt_zigMix Z.mix Z.centre Z.factor x)
  have hpos := Z.deriv_across_pos_of_slope_eq_zero hξ'
  rcases Z.isParams.mem.2.eq_or_lt with hm | hm
  · -- the coordinate increases, so it is constant between the two
    have hmono : Monotone Z.across := fun x y h ↦ by
      simp only [across, hm, sub_self, zero_mul, zero_add, one_mul]
      exact mul_le_mul_of_nonneg_left (Z.monotone_cross h) Z.span_mem.1
    have e : Z.across =ᶠ[nhds ξ] fun _ ↦ Z.across a :=
      Filter.mem_of_superset (Ioo_mem_nhds hξ.1 hξ.2) fun x hx ↦
        le_antisymm ((hmono hx.2.le).trans_eq hX.symm) (hmono hx.1.le)
    rw [e.deriv_eq, deriv_const] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨ha₁, ha₂, ha₃⟩ := Z.across_branch hm a
    obtain ⟨hb₁, hb₂, hb₃⟩ := Z.across_branch hm b
    have hlt : Z.across (-(3 / 4)) < Z.across (3 / 4) := by
      obtain ⟨h₁, h₂⟩ := (Z.across_branch hm 0).2.1 (by norm_num)
      linarith
    have he := Z.abs_eq_of_slope_eq_zero hm hξ'
    obtain ⟨h₁, h₂⟩ := hξ
    rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
    · rcases lt_trichotomy a (-(3 / 4)) with h | h | h
      · linarith [ha₁ h, hb₃ h₂]
      · subst h; linarith [hb₃ h₂]
      · linarith [(ha₂ (abs_lt.2 ⟨h, h₁⟩)).2, hb₃ h₂]
    · rcases lt_trichotomy b (3 / 4) with h | h | h
      · linarith [ha₁ h₁, (hb₂ (abs_lt.2 ⟨h₂, h⟩)).1]
      · subst h; linarith [ha₁ h₁]
      · linarith [ha₁ h₁, hb₃ h]

/-- **Beyond two a stage without line is vertical.** -/
theorem across_eq_of_two_le (ht : Z.tilt = 0) {τ : ℝ} (h : 2 ≤ τ) :
    Z.across τ = Z.span * ((1 - Z.mix) + Z.mix * Z.fade) / 2 ∧
      Z.across (-τ) = -(Z.span * ((1 - Z.mix) + Z.mix * Z.fade) / 2) := by
  have e₁ : zigAcross τ = 1 / 2 := by
    rw [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith),
      bend_of_half_le (τ := τ - 3 / 4) (by linarith)]
    norm_num
  have e₂ : zigAcross (-τ) = -(1 / 2) := by
    rw [zigAcross, bend_of_le_neg_half (τ := -τ + 3 / 4) (by linarith),
      bend_of_le_neg_half (τ := -τ - 3 / 4) (by linarith)]
    norm_num
  have e₃ : birthAcross τ = 1 / 2 := by
    rw [birthAcross, smoothTransition.one_of_one_le (by linarith)]; norm_num
  have e₄ : birthAcross (-τ) = -(1 / 2) := by
    rw [birthAcross, smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  constructor <;> simp only [across, cross, ht, e₁, e₂, e₃, e₄] <;> ring

/-- **Beyond four the height outgrows the parameter.** -/
theorem abs_le_abs_height {τ : ℝ} (h : 4 ≤ |τ|) : |τ| ≤ |Z.height τ| := by
  have hc := Z.isParams.centre
  obtain ⟨ha, ha'⟩ := Z.isParams.factor
  obtain ⟨hm₀, hm₁⟩ := Z.isParams.mem
  have key : ∀ u : ℝ, 4 ≤ u → u ≤ 2 * (u - 3 / 4) ^ 2 - 2 ∧
      u ≤ Z.factor * (u ^ 3 - 3 * Z.centre * u) := fun u hu ↦ by
    have e₁ : 4 * u ≤ u ^ 3 - 3 * Z.centre * u := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u by linarith)
        (show (0 : ℝ) ≤ u ^ 2 - 3 * Z.centre - 4 by nlinarith [hc.2])]
    exact ⟨by nlinarith, by nlinarith [mul_le_mul ha e₁ (by linarith) (by linarith)]⟩
  rcases le_abs'.1 h with h' | h'
  · obtain ⟨k₁, k₂⟩ := key (-τ) (by linarith)
    rw [abs_of_neg (by linarith : τ < 0), height, zigMix, zigHeight_of_le (by linarith)]
    refine le_trans ?_ (neg_le_abs _)
    have := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.2 hm₁)
    have := mul_le_mul_of_nonneg_left k₂ hm₀
    linarith
  · obtain ⟨k₁, k₂⟩ := key τ h'
    rw [abs_of_pos (by linarith : 0 < τ), height, zigMix, zigHeight_of_ge (by linarith)]
    refine le_trans ?_ (le_abs_self _)
    have := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.2 hm₁)
    have := mul_le_mul_of_nonneg_left k₂ hm₀
    linarith

end ZigStage

end TangleGeneral.DimensionOne
