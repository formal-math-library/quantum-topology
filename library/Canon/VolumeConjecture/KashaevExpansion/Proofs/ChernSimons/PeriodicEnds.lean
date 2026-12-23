/-
Homeomorphisms of space that commute with a lattice of horizontal translations, or move points
boundedly in hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.DegreeAtInfinity

/-!
# Jacobians of periodic maps and of maps of bounded displacement

A homeomorphism of `ℝ³` that commutes with a horizontal lattice and keeps a half-space of large
third coordinate away from the other end has positive Jacobian, and so has a map of bounded
displacement of hyperbolic space in the coordinates `(x, y, log t)`.

## Main results

* `VolumeConjecture.Expansion.det_pos_of_periodic`
* `VolumeConjecture.Expansion.det_pos_of_dist_le`
-/

noncomputable section

open Filter Topology Set Metric
open Hyperbolic Hyperbolic.CoordinateModels

namespace VolumeConjecture.Expansion

/-- The horizontal vector of a complex number. -/
def horizontal (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![w.re, w.im, 0]

/-- A continuous map commuting with a horizontal lattice moves each slab boundedly. -/
theorem exists_bound_of_periodic {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) {w₁ w₂ : ℂ} (hli : LinearIndependent ℝ ![w₁, w₂])
    (hper : ∀ (m n : ℤ) y, f (y + horizontal (m * w₁ + n * w₂)) =
      f y + horizontal (m * w₁ + n * w₂)) (S : ℝ) :
    ∃ B : ℝ, ∀ y, |y 2| ≤ S → ‖f y - y‖ ≤ B := by
  let P : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    WithLp.toLp 2 ![((x.1 : ℂ) * w₁ + x.2.1 * w₂).re, ((x.1 : ℂ) * w₁ + x.2.1 * w₂).im, x.2.2]
  have hP : Continuous P := by fun_prop
  obtain ⟨B, hB⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -S) (b := S)))).image
      ((hf.comp hP).sub hP).norm).bddAbove
  refine ⟨B, fun y hy => ?_⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex])
  set a₁ := b.repr ((y 0 : ℂ) + y 1 * Complex.I) 0
  set a₂ := b.repr ((y 0 : ℂ) + y 1 * Complex.I) 1
  have hz : (y 0 : ℂ) + y 1 * Complex.I = a₁ * w₁ + a₂ * w₂ := by
    conv_lhs => rw [← b.sum_repr ((y 0 : ℂ) + y 1 * Complex.I)]
    simp [Fin.sum_univ_two, b, a₁, a₂, Complex.real_smul]
  have hy0 : y = P (Int.fract a₁, Int.fract a₂, y 2) +
      horizontal (⌊a₁⌋ * w₁ + ⌊a₂⌋ * w₂) := by
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero, zero_add] at hre him
    ext i
    fin_cases i
    · simp [P, horizontal, ← Int.self_sub_floor]
      linear_combination hre
    · simp [P, horizontal, ← Int.self_sub_floor]
      linear_combination him
    · simp [P, horizontal]
  have hmem : ‖f (P (Int.fract a₁, Int.fract a₂, y 2)) - P (Int.fract a₁, Int.fract a₂, y 2)‖ ≤ B :=
    hB ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hy⟩, rfl⟩
  calc ‖f y - y‖ = ‖f (P (Int.fract a₁, Int.fract a₂, y 2)) -
        P (Int.fract a₁, Int.fract a₂, y 2)‖ := by
          conv_lhs => rw [hy0, hper, add_sub_add_right_eq_sub]
    _ ≤ B := hmem

/-- The absolute value of a coordinate is at most the norm. -/
theorem abs_apply_le_norm (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |v i| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v i)

/-- **A homeomorphism commuting with a horizontal lattice that keeps the upper end away from the
lower one has positive Jacobian.** -/
theorem det_pos_of_periodic (f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {w₁ w₂ : ℂ} (hli : LinearIndependent ℝ ![w₁, w₂])
    (hper : ∀ (m n : ℤ) y, f (y + horizontal (m * w₁ + n * w₂)) =
      f y + horizontal (m * w₁ + n * w₂))
    {T c : ℝ} (hupper : ∀ y, T < y 2 → c < f y 2) {x : EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivAt f D x) (hne : D.det ≠ 0) : 0 < D.det := by
  have hper' : ∀ (m n : ℤ) y, f.symm (y + horizontal (m * w₁ + n * w₂)) =
      f.symm y + horizontal (m * w₁ + n * w₂) := fun m n y => f.injective (by
    rw [hper, f.apply_symm_apply, f.apply_symm_apply])
  have hfar : ∀ b : ℝ, ∃ S : ℝ, ∀ y, S < |y 2| → b < |f y 2| := fun b => by
    obtain ⟨B, hB⟩ := exists_bound_of_periodic f.symm.continuous hli hper' b
    refine ⟨B + b, fun y hy => lt_of_not_ge fun hle => ?_⟩
    have h1 := (abs_apply_le_norm _ 2).trans (hB (f y) hle)
    rw [f.symm_apply_apply, PiLp.sub_apply] at h1
    have h2 := abs_add_le (y 2 - f y 2) (f y 2)
    rw [sub_add_cancel] at h2
    linarith
  have hupper' : ∀ b : ℝ, ∃ S : ℝ, ∀ y, S ≤ y 2 → b < f y 2 := fun b => by
    obtain ⟨S, hS⟩ := hfar (max b (-c))
    refine ⟨max (max S T) 0 + 1, fun y hy => ?_⟩
    have h1 := hS y (by
      linarith [le_max_left (max S T) 0, le_max_left S T, le_abs_self (y 2)])
    have h2 := hupper y (by linarith [le_max_left (max S T) 0, le_max_right S T])
    rcases lt_abs.1 h1 with h3 | h3
    · linarith [le_max_left b (-c)]
    · linarith [le_max_right b (-c)]
  refine det_pos_of_slab f.continuous f.injective (fun S => ?_) hupper' (fun b => ?_) hD hne
  · obtain ⟨B, hB⟩ := exists_bound_of_periodic f.continuous hli hper S
    exact ⟨B, fun y hy => ⟨(abs_apply_le_norm (f y - y) 0).trans (hB y hy),
      (abs_apply_le_norm (f y - y) 1).trans (hB y hy)⟩⟩
  obtain ⟨S, hS⟩ := hfar |b|
  refine ⟨max S 0 + 1, fun y hy => ?_⟩
  set S' := max S 0
  have hS' : S ≤ S' := le_max_left _ _
  have hlow : ∀ u, u 2 < -S' → |b| < |f u 2| := fun u hu =>
    hS u (by linarith [neg_le_abs (u 2)])
  by_contra! hcon
  have hyneg : y 2 < -S' := by linarith
  have hyb : |b| < f y 2 := by
    rcases lt_abs.1 (hlow y hyneg) with h | h
    · exact h
    · linarith [neg_abs_le b]
  -- the whole lower end would go up, and then the map would not be onto
  have hall : ∀ u, u 2 < -S' → |b| < f u 2 := fun u hu => by
    by_contra! hu'
    have hcx : IsPreconnected {v : EuclideanSpace ℝ (Fin 3) | v 2 < -S'} :=
      (convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.isLinear
        _).isPreconnected
    obtain ⟨v, hv, hvb⟩ := hcx.intermediate_value hu hyneg
      (show ContinuousOn (fun v => f v 2) _ by fun_prop) ⟨hu', hyb.le⟩
    have hv' := hlow v hv
    rw [show f v 2 = |b| from hvb, abs_abs] at hv'
    exact lt_irrefl _ hv'
  obtain ⟨S₁, hS₁⟩ := hupper' |b|
  set S₂ := max S' S₁
  obtain ⟨B, hB⟩ := exists_bound_of_periodic f.continuous hli hper S₂
  set M := max (|b| + 1) (S₂ + B + 1)
  set u := f.symm (WithLp.toLp 2 ![0, 0, -M])
  have hu : f u 2 = -M := by simp [u]
  have hM : |b| + 1 ≤ M ∧ S₂ + B + 1 ≤ M := ⟨le_max_left _ _, le_max_right _ _⟩
  rcases lt_or_ge (u 2) (-S') with h | h
  · linarith [hall u h, abs_nonneg b]
  rcases lt_or_ge (S₂) (u 2) with h' | h'
  · linarith [hS₁ u (by linarith [le_max_right S' S₁]), abs_nonneg b]
  have h1 := (abs_apply_le_norm (f u - u) 2).trans
    (hB u (abs_le.2 ⟨by linarith [le_max_left S' S₁], h'⟩))
  rw [PiLp.sub_apply, hu] at h1
  linarith [(abs_le.1 h1).1, le_max_left S' S₁]

/-- **A homeomorphism of hyperbolic space of bounded displacement has positive Jacobian.** -/
theorem det_pos_of_dist_le (h : UpperHalfSpace ≃ₜ UpperHalfSpace) {R : ℝ}
    (hR : ∀ p, dist (h p) p ≤ R) {x : EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivAt (fun x => logChartHomeomorph.symm (h (logChart x))) D x)
    (hne : D.det ≠ 0) : 0 < D.det := by
  set f := fun x => logChartHomeomorph.symm (h (logChart x))
  have h2 : ∀ y, |f y 2 - y 2| ≤ R := fun y => by
    have hlog := UpperHalfSpace.abs_log_t_sub_log_t_le (h (logChart y)) (logChart y)
    have e : f y 2 - y 2 = Real.log (h (logChart y)).t - Real.log (logChart y).t := by
      simp [f, logChartHomeomorph, logChart]
      rfl
    rw [e]
    exact hlog.trans (hR _)
  refine det_pos_of_slab (h := f) (logChartHomeomorph.symm.continuous.comp
      (h.continuous.comp logChartHomeomorph.continuous))
    (logChartHomeomorph.symm.injective.comp (h.injective.comp logChartHomeomorph.injective))
    (fun S => ⟨Real.exp S * (Real.exp R - 1), fun y hy => ?_⟩)
    (fun b => ⟨b + R + 1, fun y hy => by linarith [(abs_le.1 (h2 y)).1]⟩)
    (fun b => ⟨-(b - R - 1), fun y hy => by linarith [(abs_le.1 (h2 y)).2]⟩) hD hne
  have hz := dist_z_le (h (logChart y)) (logChart y)
  have hle : dist (h (logChart y)).z (logChart y).z ≤ Real.exp S * (Real.exp R - 1) := by
    refine hz.trans ?_
    have ht : (logChart y).t ≤ Real.exp S := by
      simpa [logChart] using (le_abs_self (y 2)).trans hy
    gcongr
    · linarith [Real.one_le_exp (dist_nonneg (x := h (logChart y)) (y := logChart y))]
    · exact hR _
  rw [Complex.dist_eq] at hle
  constructor
  · refine le_trans ?_ ((Complex.abs_re_le_norm _).trans hle)
    simp [f, logChartHomeomorph, logChart]
    rfl
  · refine le_trans ?_ ((Complex.abs_im_le_norm _).trans hle)
    simp [f, logChartHomeomorph, logChart]
    rfl

end VolumeConjecture.Expansion

end
