/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Cover
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The branches meet small spheres transversally

Far to the left a branch has slowly varying slope, so along each horizontal line in the half
plane of logarithms its distance from the origin increases strictly.  For every small radius `ε`
and every angle `θ` exactly one point of the line `im = θ` has distance `ε`; its real part is a
smooth function of `(ε, θ)`.

## Main declarations

* `SkeinStructure.PlaneCurve.RootDisc.Branches.radiusLog`: that real part.
* `SkeinStructure.PlaneCurve.RootDisc.Branches.contDiffAt_radiusLog`: it is smooth.
-/

open Metric Set Complex Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SkeinStructure.PlaneCurve

namespace RootDisc

variable {G : ℂ × ℂ → ℂ} {D : RootDisc G}

/-- A bound on the real parts of the logarithms that are used. -/
def reach (D : RootDisc G) : ℝ := Real.log D.δ - D.C - 2

/-- The half plane in which the slopes vary slowly. -/
def deep (D : RootDisc G) : Set ℂ := {ζ | ζ.re < D.reach + 1}

/-- The deep half plane lies in the half plane of the branches. -/
theorem deep_subset_halfPlane : D.deep ⊆ D.halfPlane := fun ζ (hζ : ζ.re < D.reach + 1) => by
  show ζ.re < _
  rw [reach] at hζ
  linarith [D.one_le]

/-- The half plane is invariant under the periods of the exponential. -/
theorem add_int_period_mem_halfPlane {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) (k : ℤ) :
    ζ + k * (2 * Real.pi * I) ∈ D.halfPlane := by
  show (ζ + k * (2 * Real.pi * I)).re < _
  rw [show (ζ + k * (2 * Real.pi * I)).re = ζ.re by simp]
  exact hζ

namespace Branches

variable (B : D.Branches)

/-- The shift by `k` turns acts on the slopes by the power of the monodromy. -/
theorem shift_zpow (k : ℤ) : ∀ (i : Fin B.m), ∀ ζ ∈ D.halfPlane,
    B.v i (ζ + k * (2 * Real.pi * I)) = B.v ((B.monodromy ^ k) i) ζ := by
  induction k using Int.induction_on with
  | zero => intro i ζ _; simp
  | succ k ih =>
    intro i ζ hζ
    rw [show ζ + ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * I) =
        (ζ + (k : ℤ) * (2 * Real.pi * I)) + 2 * Real.pi * I by push_cast; ring,
      B.shift _ _ (add_int_period_mem_halfPlane hζ _), ih _ _ hζ, zpow_add_one,
      Equiv.Perm.mul_apply]
  | pred k ih =>
    intro i ζ hζ
    have h := B.shift (B.monodromy⁻¹ i) _ (add_int_period_mem_halfPlane hζ (-(k : ℤ) - 1))
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      show ζ + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I =
        ζ + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring, ih _ _ hζ] at h
    rw [← h, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- The square of the distance from the origin of the point of a branch. -/
def sqDist (i : Fin B.m) (ζ : ℂ) : ℝ := Real.exp (2 * ζ.re) * (1 + ‖B.v i ζ‖ ^ 2)

/-- The Hermitian product of the point of a branch and its derivative, divided by the square of
the modulus of the first coordinate. -/
def speed (i : Fin B.m) (ζ : ℂ) : ℂ :=
  1 + conj (B.v i ζ) * (B.v i ζ + deriv (B.v i) ζ)

/-- The slope of a branch is differentiable on the half plane. -/
theorem hasDerivAt_v (i : Fin B.m) {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) :
    HasDerivAt (B.v i) (deriv (B.v i) ζ) ζ :=
  ((B.differentiableOn i).differentiableAt (D.isOpen_halfPlane.mem_nhds hζ)).hasDerivAt

/-- The slope of a branch is smooth as a real map. -/
theorem contDiffAt_v (i : Fin B.m) {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) :
    ContDiffAt ℝ ∞ (B.v i) ζ :=
  ((B.contDiffOn i).contDiffAt (D.isOpen_halfPlane.mem_nhds hζ)).restrict_scalars ℝ

/-- The derivative of the squared distance to the origin along a path in the half plane. -/
theorem hasDerivAt_sqDist (i : Fin B.m) {γ : ℝ → ℂ} {a : ℂ} {t : ℝ} (hγ : HasDerivAt γ a t)
    (hζ : γ t ∈ D.halfPlane) :
    HasDerivAt (fun s => B.sqDist i (γ s))
      (2 * Real.exp (2 * (γ t).re) * (B.speed i (γ t) * a).re) t := by
  have hre : HasDerivAt (fun s => (γ s).re) a.re t := reCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have hv : HasDerivAt (fun s => B.v i (γ s)) (a • deriv (B.v i) (γ t)) t :=
    (B.hasDerivAt_v i hζ).scomp t hγ
  refine ((hre.const_mul 2).exp.mul (hv.norm_sq.const_add 1)).congr_deriv ?_
  simp [speed, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Deep in the half plane the speed of a branch has positive real part. -/
theorem re_speed_pos (i : Fin B.m) {ζ : ℂ} (hζ : ζ ∈ D.deep) : 0 < (B.speed i ζ).re := by
  have hder : ‖deriv (B.v i) ζ‖ < 1 := B.norm_deriv_lt_one i (by
    have h : ζ.re < D.reach + 1 := hζ
    rw [reach] at h
    linarith)
  have h1 : |(conj (B.v i ζ) * deriv (B.v i) ζ).re| ≤ ‖B.v i ζ‖ := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hder.le
  have h2 : (B.speed i ζ).re = 1 + ‖B.v i ζ‖ ^ 2 + (conj (B.v i ζ) * deriv (B.v i) ζ).re := by
    simp [speed, Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [sq_nonneg (‖B.v i ζ‖ - 1 / 2), (abs_le.1 h1).1]

/-- The logarithm with real part `u` and imaginary part `θ`. -/
def logPoint (u θ : ℝ) : ℂ := (u : ℂ) + (θ : ℂ) * I

/-- The real part of a logarithmic point is its first coordinate. -/
theorem logPoint_re (u θ : ℝ) : (logPoint u θ).re = u := by simp [logPoint]

/-- Logarithmic points of small radius lie deep in the half plane. -/
theorem logPoint_mem {u : ℝ} (θ : ℝ) (hu : u < D.reach + 1) : logPoint u θ ∈ D.deep := by
  show (logPoint u θ).re < _
  rwa [logPoint_re]

/-- Logarithmic points depend smoothly on radius and angle. -/
theorem contDiff_logPoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => logPoint p.1 p.2 :=
  (ofRealCLM.contDiff.comp contDiff_fst).add
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

/-- The derivative of the logarithmic point in the radial coordinate. -/
theorem hasDerivAt_logPoint_left (θ u : ℝ) : HasDerivAt (fun s => logPoint s θ) 1 u :=
  ((ofRealCLM.hasDerivAt (x := u)).add_const _).congr_deriv (by simp)

/-- The radial derivative of the squared distance along a branch. -/
theorem hasDerivAt_sqDist_left (i : Fin B.m) {u : ℝ} (θ : ℝ) (hu : u < D.reach + 1) :
    HasDerivAt (fun s => B.sqDist i (logPoint s θ))
      (2 * Real.exp (2 * u) * (B.speed i (logPoint u θ)).re) u := by
  simpa [logPoint_re] using B.hasDerivAt_sqDist i (hasDerivAt_logPoint_left θ u)
    (deep_subset_halfPlane (logPoint_mem θ hu))

/-- Along a ray the squared distance grows strictly. -/
theorem strictMonoOn_sqDist (i : Fin B.m) (θ : ℝ) :
    StrictMonoOn (fun u => B.sqDist i (logPoint u θ)) (Set.Iio (D.reach + 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio _)
    (fun u hu => (B.hasDerivAt_sqDist_left i θ hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Iio] at hu
  rw [(B.hasDerivAt_sqDist_left i θ hu).deriv]
  exact mul_pos (by positivity) (B.re_speed_pos i (logPoint_mem θ hu))

/-- The radii that are used. -/
def radii (D : RootDisc G) : Set ℝ := Set.Ioo 0 (Real.exp D.reach)

/-- Every small radius is reached on every ray of a branch. -/
theorem exists_sqDist_eq (i : Fin B.m) (θ : ℝ) {ε : ℝ} (hε : ε ∈ radii D) :
    ∃ u < D.reach + 1, B.sqDist i (logPoint u θ) = ε ^ 2 := by
  set u₀ := min (D.reach - 1) (Real.log (ε / (1 + D.C))) with hu₀
  have hC : 1 ≤ 1 + D.C := by linarith [D.one_le]
  have h0 : u₀ ≤ D.reach := (min_le_left _ _).trans (by linarith)
  have hlow : B.sqDist i (logPoint u₀ θ) ≤ ε ^ 2 := by
    have hv := (B.norm_lt i (logPoint u₀ θ)
      (deep_subset_halfPlane (logPoint_mem θ (by linarith)))).le
    have he : Real.exp u₀ * (1 + D.C) ≤ ε := by
      have h := Real.exp_le_exp.2 (min_le_right (D.reach - 1) (Real.log (ε / (1 + D.C))))
      rw [Real.exp_log (div_pos hε.1 (by linarith)), le_div_iff₀ (by linarith)] at h
      exact h
    rw [sqDist, logPoint_re, two_mul, Real.exp_add, ← sq]
    calc Real.exp u₀ ^ 2 * (1 + ‖B.v i (logPoint u₀ θ)‖ ^ 2)
        ≤ Real.exp u₀ ^ 2 * (1 + D.C) ^ 2 := by
          gcongr
          nlinarith [norm_nonneg (B.v i (logPoint u₀ θ)), D.one_le]
      _ = (Real.exp u₀ * (1 + D.C)) ^ 2 := by ring
      _ ≤ ε ^ 2 := by gcongr
  have hhigh : ε ^ 2 ≤ B.sqDist i (logPoint D.reach θ) := by
    rw [sqDist, logPoint_re, two_mul, Real.exp_add, ← sq]
    calc ε ^ 2 ≤ Real.exp D.reach ^ 2 := by have := hε.1; gcongr; exact hε.2.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc h0 (f := fun u => B.sqDist i (logPoint u θ))
    (fun u hu => (B.hasDerivAt_sqDist_left i θ (hu.2.trans_lt (lt_add_one _))).continuousAt
      |>.continuousWithinAt) ⟨hlow, hhigh⟩
  exact ⟨u, hu.2.trans_lt (lt_add_one _), h⟩

open Classical in
/-- For a radius in `radii D`, the real part of the logarithm at which the branch `i`, on the
line of imaginary part `θ`, has this distance from the origin; `0` for other radii. -/
def radiusLog (i : Fin B.m) (ε θ : ℝ) : ℝ :=
  if h : ε ∈ radii D then (B.exists_sqDist_eq i θ h).choose else 0

/-- The logarithmic radius stays deep in the half plane. -/
theorem radiusLog_lt (i : Fin B.m) {ε : ℝ} (θ : ℝ) (hε : ε ∈ radii D) :
    B.radiusLog i ε θ < D.reach + 1 := by
  rw [radiusLog, dif_pos hε]
  exact (B.exists_sqDist_eq i θ hε).choose_spec.1

/-- At the logarithmic radius the branch meets the sphere of radius `ε`. -/
theorem sqDist_radiusLog (i : Fin B.m) {ε : ℝ} (θ : ℝ) (hε : ε ∈ radii D) :
    B.sqDist i (logPoint (B.radiusLog i ε θ) θ) = ε ^ 2 := by
  rw [radiusLog, dif_pos hε]
  exact (B.exists_sqDist_eq i θ hε).choose_spec.2

/-- The logarithmic radius is the only one at which the branch meets the sphere. -/
theorem eq_radiusLog (i : Fin B.m) {ε u θ : ℝ} (hε : ε ∈ radii D) (hu : u < D.reach + 1)
    (h : B.sqDist i (logPoint u θ) = ε ^ 2) : u = B.radiusLog i ε θ :=
  (B.strictMonoOn_sqDist i θ).injOn hu (B.radiusLog_lt i θ hε)
    (h.trans (B.sqDist_radiusLog i θ hε).symm)

/-- **The real part is a smooth function of the radius and the angle.** -/
theorem contDiffAt_radiusLog (i : Fin B.m) {ε : ℝ} (θ : ℝ) (hε : ε ∈ radii D) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => B.radiusLog i p.1 p.2) (ε, θ) := by
  set W : Set (ℝ × ℝ) := {q | q.2 < D.reach + 1} with hWdef
  have hW : IsOpen W := isOpen_lt continuous_snd continuous_const
  have hΦ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.sqDist i (logPoint q.2 q.1)) W := fun q hq => by
    have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => logPoint q.2 q.1) q :=
      (contDiff_logPoint.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
    have hv := (B.contDiffAt_v i (deep_subset_halfPlane (logPoint_mem q.1 hq))).comp q hl
    exact (((contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp q hl)).exp).mul
      (contDiffAt_const.add (hv.norm_sq ℝ))).contDiffWithinAt
  set u := B.radiusLog i ε θ with hu
  have huW : ((θ, u) : ℝ × ℝ) ∈ W := B.radiusLog_lt i θ hε
  have hd : fderiv ℝ (fun q : ℝ × ℝ => B.sqDist i (logPoint q.2 q.1)) (θ, u) (0, 1) ≠ 0 := by
    have h1 := ((hΦ.contDiffAt (hW.mem_nhds huW)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => ((θ, s) : ℝ × ℝ)) (0, 1) u :=
      (hasDerivAt_const u θ).prodMk (hasDerivAt_id u)
    rw [show fderiv ℝ (fun q : ℝ × ℝ => B.sqDist i (logPoint q.2 q.1)) (θ, u) (0, 1) = _ from
      (h1.comp_hasDerivAt u h2).unique (B.hasDerivAt_sqDist_left i θ (B.radiusLog_lt i θ hε))]
    exact (mul_pos (by positivity) (B.re_speed_pos i
      (logPoint_mem θ (B.radiusLog_lt i θ hε)))).ne'
  obtain ⟨e, hmem, hsub, he, hdiff⟩ := exists_implicit_chart hW hΦ huW hd
  dsimp only at he hdiff
  rw [B.sqDist_radiusLog i θ hε] at hdiff
  have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1 ^ 2)) (ε, θ) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.pow 2)
  refine ((contDiffAt_snd.comp (ε, θ) (hdiff.comp (ε, θ) hsq)).congr_of_eventuallyEq ?_)
  have htarget : ((θ, ε ^ 2) : ℝ × ℝ) ∈ e.target := by
    have h := e.map_source hmem
    rw [he] at h
    dsimp only at h
    rwa [hu, B.sqDist_radiusLog i θ hε] at h
  have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (ε, θ), p.1 ∈ radii D ∧ (p.2, p.1 ^ 2) ∈ e.target :=
    ((continuous_fst.tendsto ((ε, θ) : ℝ × ℝ)).eventually
      (show radii D ∈ 𝓝 ε from isOpen_Ioo.mem_nhds hε)).and
      (hsq.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget))
  filter_upwards [hnhds] with p ⟨hp, ht⟩
  have h := e.right_inv ht
  rw [he, Prod.ext_iff] at h
  refine (B.eq_radiusLog i hp (hsub (e.map_target ht)) ?_).symm
  have h2 : B.sqDist i (logPoint (e.symm (p.2, p.1 ^ 2)).2 (e.symm (p.2, p.1 ^ 2)).1) =
      p.1 ^ 2 := h.2
  rwa [show (e.symm (p.2, p.1 ^ 2)).1 = p.2 from h.1] at h2

/-- A turn about the origin moves the real part to that of the image branch. -/
theorem radiusLog_add_int_period (i : Fin B.m) {ε : ℝ} (θ : ℝ) (k : ℤ) (hε : ε ∈ radii D) :
    B.radiusLog i ε (θ + k * (2 * Real.pi)) = B.radiusLog ((B.monodromy ^ k) i) ε θ := by
  refine B.eq_radiusLog _ hε (B.radiusLog_lt i _ hε) ?_
  rw [← B.sqDist_radiusLog i (θ + k * (2 * Real.pi)) hε, sqDist, sqDist, logPoint_re, logPoint_re]
  congr 3
  rw [← B.shift_zpow k i _ (deep_subset_halfPlane (logPoint_mem θ (B.radiusLog_lt i _ hε)))]
  congr 2
  simp [logPoint]
  ring

end Branches

end RootDisc

end SkeinStructure.PlaneCurve
