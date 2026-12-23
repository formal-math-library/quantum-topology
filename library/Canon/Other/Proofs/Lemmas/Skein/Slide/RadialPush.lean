import Canon.Other.Proofs.Lemmas.Skein.Slide.SquashProfiles

/-!
# The radial push of the plane of angles

The plane without the origin is pushed radially outside the circle of radius `12/5`, without
moving the points at distance at least `13/5`; the derivative has positive determinant.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- The Euclidean length of a vector of angles. -/
def radius (u : ℝ × ℝ) : ℝ := √(u.1 ^ 2 + u.2 ^ 2)

lemma sq_radius (u : ℝ × ℝ) : radius u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)

lemma abs_fst_le_radius (u : ℝ × ℝ) : |u.1| ≤ radius u :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg u.2])

lemma abs_snd_le_radius (u : ℝ × ℝ) : |u.2| ≤ radius u :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg u.1])

lemma radius_pos {u : ℝ × ℝ} (h : u ≠ 0) : 0 < radius u := by
  refine Real.sqrt_pos.2 ?_
  by_contra hle
  refine h (Prod.ext ?_ ?_)
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])

lemma radius_smul {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) : radius (c • u) = c * radius u := by
  simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The radial push away from the origin. -/
def radial (u : ℝ × ℝ) : ℝ × ℝ := (push (radius u) / radius u) • u

lemma radial_of_le {u : ℝ × ℝ} (h : 13 / 5 ≤ radius u) : radial u = u := by
  rw [radial, push_of_le h, div_self (by linarith), one_smul]

lemma radial_ratio_pos {u : ℝ × ℝ} (h : u ≠ 0) : 0 < push (radius u) / radius u :=
  div_pos (by linarith [lt_push (radius_pos h)]) (radius_pos h)

lemma radius_radial {u : ℝ × ℝ} (h : u ≠ 0) : radius (radial u) = push (radius u) := by
  rw [radial, radius_smul (radial_ratio_pos h).le, div_mul_cancel₀ _ (radius_pos h).ne']

lemma radial_injOn : InjOn radial {0}ᶜ := fun u hu w hw h => by
  have hr : radius u = radius w := strictMono_push.injective
    (by rw [← radius_radial hu, ← radius_radial hw, h])
  rw [radial, radial, hr] at h
  exact smul_right_injective _ (radial_ratio_pos hw).ne' h

lemma radial_fst_mem {u : ℝ × ℝ} (h : u ≠ 0) (h₁ : u.1 ∈ Ioc (-π) π) :
    (radial u).1 ∈ Ioc (-π) π := by
  by_cases hr : 13 / 5 ≤ radius u
  · rwa [radial_of_le hr]
  · have := abs_fst_le_radius (radial u)
    rw [radius_radial h] at this
    obtain ⟨a, b⟩ := abs_le.1 this
    constructor <;> linarith [push_lt (not_le.1 hr), pi_gt_three]

lemma radial_snd_mem {u : ℝ × ℝ} (h : u ≠ 0) (h₂ : u.2 ∈ Ioc (-π) π) :
    (radial u).2 ∈ Ioc (-π) π := by
  by_cases hr : 13 / 5 ≤ radius u
  · rwa [radial_of_le hr]
  · have := abs_snd_le_radius (radial u)
    rw [radius_radial h] at this
    obtain ⟨a, b⟩ := abs_le.1 this
    constructor <;> linarith [push_lt (not_le.1 hr), pi_gt_three]

lemma contDiffAt_radial {u : ℝ × ℝ} (h : u ≠ 0) : ContDiffAt ℝ ∞ radial u := by
  have hq : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := (Real.sqrt_pos.1 (radius_pos h)).ne'
  have hr : ContDiffAt ℝ ∞ radius u :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt hq
  exact ((contDiff_push.contDiffAt.comp u hr).div hr (radius_pos h).ne').smul contDiffAt_id

/-- The derivative of the radial push has positive determinant. -/
lemma exists_hasFDerivAt_radial {u : ℝ × ℝ} (h : u ≠ 0) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt radial L u ∧ 0 < LinearMap.det L.toLinearMap := by
  set N := radius u with hN
  have hpos : 0 < N := radius_pos h
  set g' := (deriv push N * N - push N) / N ^ 2 with hg'
  set ℓ : ℝ × ℝ →L[ℝ] ℝ :=
    (u.1 / N) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.2 / N) • ContinuousLinearMap.snd ℝ ℝ ℝ with hℓ
  have hq : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := (Real.sqrt_pos.1 (radius_pos h)).ne'
  have hr : HasFDerivAt radius ℓ u := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).pow 2)
    refine (h1.sqrt hq).congr_fderiv ?_
    rw [hℓ, hN, radius]
    ext <;> simp <;> field_simp
  have hg : HasDerivAt (fun s => push s / s) g' N := by
    exact (((contDiff_push.differentiable (by simp) N).hasDerivAt).fun_div (hasDerivAt_id N)
      hpos.ne').congr_deriv (by simp [hg'])
  have hd : HasFDerivAt radial ((push N / N) • ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      (g' • ℓ).smulRight u) u :=
    HasFDerivAt.fun_smul (c := fun w => push (radius w) / radius w) (f := fun w => w)
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun t => push t / t) u hg hr) (hasFDerivAt_id u)
  refine ⟨_, hd, ?_⟩
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hℓ, Module.Basis.finTwoProd]
  have hsq : u.1 ^ 2 + u.2 ^ 2 = N ^ 2 := (sq_radius u).symm
  have key : 0 < push N / N * deriv push N :=
    mul_pos (radial_ratio_pos h) (deriv_push_pos N)
  rw [← sub_pos]
  refine key.trans_eq ?_
  have e : push N / N + g' * N = deriv push N := by rw [hg']; field_simp; ring
  have hN' : u.1 / N * u.1 + u.2 / N * u.2 = N := by field_simp; linear_combination hsq
  linear_combination (-(push N / N)) * e - push N / N * g' * hN'

end Canon.Skein.Torus
