/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.AnnulusClosure.SideCycles
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Page
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Unitary

/-!
# Links in the two solid tori about the Hopf circles

A link of the sphere some of whose components are swept in the angle of the first coordinate, the
others in that of the second, the two groups in complementary solid tori, is shrunk to thin
satellites of the Hopf circles.  In the coordinates `(x + y, x - y)` both circles are braids of
one strand, and the link becomes the closure of the braid of two small bundles turning about one
another.

## Main definitions

* `SkeinStructure.PlaneCurve.sphereRay`: the point of the sphere on the ray of a vector of `ℂ²`.
* `SkeinStructure.PlaneCurve.hopfLoop`: the loop of the two bundles.

## Main results

* `SkeinStructure.PlaneCurve.exists_isClosure_of_hopfPair`.
-/

open scoped Manifold ContDiff Topology
open Metric Complex Braid Homfly.AnnulusLoop

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

variable {n m k l : ℕ}

/-! ### Rays -/

/-- The point of the unit sphere of `ℝ⁴` on the ray of a vector of `ℂ²`. -/
def sphereRay (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) := ‖toReal q‖⁻¹ • toReal q

/-- The real form of a nonzero vector is nonzero. -/
theorem toReal_ne_zero {q : ℂ × ℂ} (hq : q ≠ 0) : toReal q ≠ 0 := fun h =>
  hq (toReal_injective (h.trans (map_zero toReal).symm))

/-- The point on the ray has norm one. -/
theorem norm_sphereRay {q : ℂ × ℂ} (hq : q ≠ 0) : ‖sphereRay q‖ = 1 :=
  norm_smul_inv_norm (toReal_ne_zero hq)

/-- Vectors with one point of the sphere on their rays are positive multiples of one another. -/
theorem exists_smul_of_sphereRay_eq {q q' : ℂ × ℂ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : sphereRay q = sphereRay q') : ∃ c : ℝ, 0 < c ∧ q' = c • q := by
  have h1 : 0 < ‖toReal q‖ := norm_pos_iff.2 (toReal_ne_zero hq)
  have h2 : 0 < ‖toReal q'‖ := norm_pos_iff.2 (toReal_ne_zero hq')
  refine ⟨‖toReal q'‖ * ‖toReal q‖⁻¹, by positivity, toReal_injective ?_⟩
  rw [map_smul, mul_smul]
  show _ = ‖toReal q'‖ • sphereRay q
  rw [h, sphereRay, smul_inv_smul₀ h2.ne']

/-- A positive multiple has the same point on its ray. -/
theorem sphereRay_smul {c : ℝ} (hc : 0 < c) (q : ℂ × ℂ) : sphereRay (c • q) = sphereRay q := by
  rw [sphereRay, sphereRay, map_smul, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

/-- The point on the ray of a smooth nonvanishing map is smooth. -/
theorem contDiff_sphereRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → ℂ × ℂ}
    (hq : ContDiff ℝ ∞ q) (h0 : ∀ x, q x ≠ 0) : ContDiff ℝ ∞ fun x => sphereRay (q x) := by
  have hv : ContDiff ℝ ∞ fun x => toReal (q x) := toReal.contDiff.comp hq
  exact ((hv.norm ℝ fun x => toReal_ne_zero (h0 x)).inv fun x =>
    norm_ne_zero_iff.2 (toReal_ne_zero (h0 x))).smul hv

/-- A curve whose velocity is never a real multiple of its position has rays that move. -/
theorem deriv_sphereRay_ne_zero {q : ℝ → ℂ × ℂ} {q' : ℂ × ℂ} {t : ℝ} (hq : HasDerivAt q q' t)
    (h0 : q t ≠ 0) (h : ∀ c : ℝ, q' ≠ c • q t) : deriv (fun x => sphereRay (q x)) t ≠ 0 := by
  intro hd
  have hv : HasDerivAt (fun x => toReal (q x)) (toReal q') t :=
    toReal.hasFDerivAt.comp_hasDerivAt t hq
  have hg : HasDerivAt (fun x => ‖toReal (q x)‖⁻¹) (deriv (fun x => ‖toReal (q x)‖⁻¹) t) t :=
    ((hv.differentiableAt.norm ℝ (toReal_ne_zero h0)).fun_inv
      (norm_ne_zero_iff.2 (toReal_ne_zero h0))).hasDerivAt
  have hne : ‖toReal (q t)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (toReal_ne_zero h0))
  have e : ‖toReal (q t)‖⁻¹ • toReal q' +
      deriv (fun x => ‖toReal (q x)‖⁻¹) t • toReal (q t) = 0 := by
    rw [← hd]
    exact (hg.fun_smul hv).deriv.symm
  refine h (-deriv (fun x => ‖toReal (q x)‖⁻¹) t / ‖toReal (q t)‖⁻¹) (toReal_injective ?_)
  rw [map_smul, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hne, neg_smul]
  exact eq_neg_of_add_eq_zero_left e

/-- A rotation is smooth. -/
theorem contDiff_rotate (w : ℂ × ℂ) : ContDiff ℝ ∞ (rotate w) :=
  (rotate w).contDiff.restrict_scalars ℝ

/-- The rotated point on the ray of a smooth map is smooth. -/
theorem contDiff_sphereRay_rotate (w : ℂ × ℂ) {q : ℝ × ℝ → ℂ × ℂ} (hq : ContDiff ℝ ∞ q)
    (h0 : ∀ x, rotate w (q x) ≠ 0) : ContDiff ℝ ∞ fun x => sphereRay (rotate w (q x)) := by
  have h : ContDiff ℝ ∞ fun x => rotate w (q x) := ContDiff.comp (contDiff_rotate w) hq
  exact contDiff_sphereRay h h0

/-- A unitary change of coordinates moves rays to rays. -/
theorem sphereRay_rotate {w : ℂ × ℂ} (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (q : ℂ × ℂ) :
    sphereRay (rotate w q) = toReal (rotate w (complexCoords (sphereRay q) 0,
      complexCoords (sphereRay q) 1)) := by
  have hn : ‖toReal (rotate w q)‖ = ‖toReal q‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toReal_sq, norm_toReal_sq,
      herm_rotate hw]
  have e : sphereRay q = toReal (‖toReal q‖⁻¹ • q) := (map_smul toReal _ _).symm
  rw [e, complexCoords_toReal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta]
  rw [sphereRay, hn, ← Complex.coe_smul ‖toReal q‖⁻¹ q, map_smul, Complex.coe_smul, map_smul]

/-- The rotated ray of a curve moves if its velocity is no multiple of its position. -/
theorem deriv_sphereRay_rotate_ne_zero {w : ℂ × ℂ} (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1)
    {q : ℝ → ℂ × ℂ} {q' : ℂ × ℂ} {t : ℝ} (hq : HasDerivAt q q' t) (h0 : rotate w (q t) ≠ 0)
    (h : ∀ c : ℝ, q' ≠ c • q t) : deriv (fun x => sphereRay (rotate w (q x))) t ≠ 0 := by
  set R := (rotate w).restrictScalars ℝ with hR
  have hd : HasDerivAt (fun x => R (q x)) (R q') t := R.hasFDerivAt.comp_hasDerivAt t hq
  refine deriv_sphereRay_ne_zero (q := fun x => R (q x)) hd h0 fun c hc => h c ?_
  rw [← map_smul R] at hc
  rw [← unrotate_rotate hw q', ← unrotate_rotate hw (c • q t)]
  exact congrArg (unrotate w) hc

/-! ### Loops -/

/-- A radial map of the plane into the disc, for each `t ≥ 0`. -/
def diskPoint (t : ℝ) (v : ℂ) : ℂ := ((Real.sqrt (1 + t * ‖v‖ ^ 2))⁻¹ : ℝ) • v

/-- The radial map into the disc is injective. -/
theorem diskPoint_injective {t : ℝ} (ht : 0 ≤ t) : Function.Injective (diskPoint t) := by
  intro v v' h
  have hpos : ∀ u : ℂ, 0 < 1 + t * ‖u‖ ^ 2 := fun u => by positivity
  have hn := congrArg (fun u : ℂ => ‖u‖ ^ 2) h
  simp only [diskPoint, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (hpos _).le] at hn
  have hvv : ‖v‖ ^ 2 = ‖v'‖ ^ 2 := by
    field_simp at hn
    linarith
  simp only [diskPoint, hvv] at h
  exact smul_right_injective ℂ (inv_ne_zero (Real.sqrt_pos.2 (hpos v')).ne') h

/-- The norm of the image in the disc. -/
theorem norm_diskPoint_one_sq (v : ℂ) : ‖diskPoint 1 v‖ ^ 2 = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  simp only [diskPoint, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, one_mul,
    Real.sq_sqrt hpos.le]
  ring

/-- The point of the sphere on the ray of `(exp (θ i), v)`, as a point of the sweep in the angle
of the first coordinate. -/
theorem sphereRay_exp (θ : ℝ) (v : ℂ) :
    sphereRay (Complex.exp (θ * I), v) =
      toReal ((Real.sqrt (1 - ‖diskPoint 1 v‖ ^ 2) : ℂ) * Complex.exp (θ * I), diskPoint 1 v) := by
  have hpos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hn : ‖toReal (Complex.exp (θ * I), v)‖ = Real.sqrt (1 + ‖v‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (toReal (Complex.exp (θ * I), v))), norm_toReal_sq]
    simp [herm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_pow]
  rw [sphereRay, hn, ← map_smul toReal, norm_diskPoint_one_sq,
    show 1 - ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) = (1 + ‖v‖ ^ 2)⁻¹ by field_simp; ring, Real.sqrt_inv]
  simp [diskPoint, Complex.real_smul]

variable {π : Equiv.Perm (Fin n)} {π' : Equiv.Perm (Fin m)}
  {Y : Fin n → ℝ → ℂ} {Y' : Fin m → ℝ → ℂ}

/-- Small copies of two loops about two opposite points of the unit circle, which turn with the
angle. -/
def hopfLoop (c : ℂ) (ε : ℝ) (Y : Fin n → ℝ → ℂ) (Y' : Fin m → ℝ → ℂ) : Fin (n + m) → ℝ → ℂ :=
  Fin.append (fun a θ => Complex.exp (θ * I) + c * ε * Y a θ)
    fun b θ => -Complex.exp (θ * I) + ε * Y' b θ

/-- A full turn does not change the point of the circle. -/
theorem exp_add_two_pi (θ : ℝ) :
    Complex.exp ((θ + 2 * Real.pi : ℝ) * I) = Complex.exp (θ * I) := by
  rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Small copies of two loops about opposite points form a loop. -/
theorem isPlaneLoop_hopfLoop (hY : IsPlaneLoop π Y) (hY' : IsPlaneLoop π' Y') {c : ℂ} {ε : ℝ}
    (hc : ‖c‖ = 1) (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1) (hεY' : ∀ b θ, ε * ‖Y' b θ‖ < 1) :
    IsPlaneLoop (sideEquiv π π') (hopfLoop c ε Y Y') := by
  have he : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (θ * I) :=
    (ofRealCLM.contDiff.mul contDiff_const).cexp
  have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have hsep : ∀ θ a b, hopfLoop c ε Y Y' (Fin.castAdd m a) θ ≠
      hopfLoop c ε Y Y' (Fin.natAdd n b) θ := fun θ a b h => by
    simp only [hopfLoop, Fin.append_left, Fin.append_right] at h
    have h1 : (2 : ℂ) * Complex.exp (θ * I) = ε * Y' b θ - c * ε * Y a θ := by
      linear_combination h
    have h2 := (congrArg (‖·‖) h1).trans_le (norm_sub_le _ _)
    simp only [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hε.le, one_mul, mul_one, Complex.norm_ofNat] at h2
    linarith [hεY a θ, hεY' b θ]
  refine ⟨fun i => ?_, fun θ i j h => ?_, fun i θ => ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [hopfLoop, Fin.append_left]
      exact he.add (contDiff_const.mul (hY.contDiff a))
    · simp only [hopfLoop, Fin.append_right]
      exact he.neg.add (contDiff_const.mul (hY'.contDiff b))
  · induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left a' =>
        simp only [hopfLoop, Fin.append_left] at h
        rw [hY.injective θ a a' (mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.1
          (hc ▸ one_ne_zero)) hεc) (add_left_cancel h))]
      | right b => exact absurd h (hsep θ a b)
    | right b =>
      induction j using Fin.addCases with
      | left a => exact absurd h.symm (hsep θ a b)
      | right b' =>
        simp only [hopfLoop, Fin.append_right] at h
        rw [hY'.injective θ b b' (mul_left_cancel₀ hεc (add_left_cancel h))]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [hopfLoop, Fin.append_left, sideEquiv_castAdd, exp_add_two_pi, hY.shift]
    · simp only [hopfLoop, Fin.append_right, sideEquiv_natAdd, exp_add_two_pi, hY'.shift]

/-- Drawing a loop of points in the disc gives a homotopic loop. -/
theorem IsPlaneLoop.planeHomotopic_diskPoint {A : Type*} {ρ : Equiv.Perm A} {Z : A → ℝ → ℂ}
    (hl : IsPlaneLoop ρ Z) : PlaneHomotopic ρ Z fun a θ => diskPoint 1 (Z a θ) := by
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, 0 ≤ τ u := Real.smoothTransition.nonneg
  refine ⟨fun u a θ => diskPoint (τ u) (Z a θ), fun a => ?_,
    fun u _ => ⟨fun a => ?_, fun θ a b h => hl.injective θ a b (diskPoint_injective (hτ u) h),
      fun a θ => by simp only [hl.shift]⟩, ?_, ?_⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Z a p.2 :=
      (hl.contDiff a).comp contDiff_snd
    have hpos : ∀ p : ℝ × ℝ, (1 : ℝ) + τ p.1 * ‖Z a p.2‖ ^ 2 ≠ 0 := fun p => by
      nlinarith [hτ p.1, sq_nonneg ‖Z a p.2‖]
    exact (((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (h2.norm_sq ℝ))).sqrt hpos).inv fun p => Real.sqrt_ne_zero'.2
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hτ p.1) (sq_nonneg _)))).smul h2
  · exact (((contDiff_const.add (contDiff_const.mul ((hl.contDiff a).norm_sq ℝ))).sqrt
      fun θ => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hτ u) (sq_nonneg _))).ne').inv
        fun θ => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg (hτ u) (sq_nonneg _)))).ne').smul (hl.contDiff a)
  · funext a θ
    simp [τ, diskPoint, Real.smoothTransition.zero]
  · funext a θ
    simp [τ, Real.smoothTransition.one]

/-- Turning the first bundle about its centre and drawing the loop in the disc keep the braid. -/
theorem HasPlaneBraid.hopfLoop_disk (hY : IsPlaneLoop π Y) (hY' : IsPlaneLoop π' Y') {ε : ℝ}
    (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1) (hεY' : ∀ b θ, ε * ‖Y' b θ‖ < 1)
    {β : BraidGroup (n + m)} (hβ : HasPlaneBraid (sideEquiv π π') (hopfLoop 1 ε Y Y') β) :
    IsPlaneLoop (sideEquiv π π') (fun a θ => diskPoint 1 (hopfLoop (-1) ε Y Y' a θ)) ∧
      HasPlaneBraid (sideEquiv π π') (fun a θ => diskPoint 1 (hopfLoop (-1) ε Y Y' a θ)) β := by
  set c : ℝ → ℂ := fun u => Complex.exp ((u * Real.pi : ℝ) * I) with hc
  have hc1 : ∀ u, ‖c u‖ = 1 := fun u => Complex.norm_exp_ofReal_mul_I _
  have hcs : ContDiff ℝ ∞ c :=
    ((ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const).cexp
  have e1 : PlaneHomotopic (sideEquiv π π') (hopfLoop 1 ε Y Y') (hopfLoop (-1) ε Y Y') := by
    refine ⟨fun u => hopfLoop (c u) ε Y Y', fun i => ?_,
      fun u _ => isPlaneLoop_hopfLoop hY hY' (hc1 u) hε hεY hεY', ?_, ?_⟩
    · have he : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.2 * I) :=
        ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [hopfLoop, Fin.append_left]
        exact he.add (((hcs.comp contDiff_fst).mul contDiff_const).mul
          ((hY.contDiff a).comp contDiff_snd))
      · simp only [hopfLoop, Fin.append_right]
        exact he.neg.add (contDiff_const.mul ((hY'.contDiff b).comp contDiff_snd))
    · simp [hc]
    · simp [hc, Complex.exp_pi_mul_I]
  have hl := e1.isPlaneLoop_right
  have e2 := hl.planeHomotopic_diskPoint
  exact ⟨e2.isPlaneLoop_right, (hβ.of_homotopic e1).of_homotopic e2⟩

/-! ### The isotopy -/

/-- A sheared point over the angle `θ`. -/
def shearPoint (κ s θ : ℝ) (y : ℂ) : ℂ × ℂ := (Complex.exp (θ * I) - κ * y, s * y)

/-- Sheared points on one ray have equal heights and angles equal up to turns. -/
theorem shearPoint_smul_inj {κ s : ℝ} (hs : s ≠ 0) {θ θ' : ℝ} {y y' : ℂ} {c : ℝ} (hc : 0 < c)
    (h : shearPoint κ s θ' y' = c • shearPoint κ s θ y) :
    y' = y ∧ ∃ j : ℤ, θ' = θ + j * (2 * Real.pi) := by
  simp only [shearPoint, Prod.smul_mk, Prod.mk.injEq, Complex.real_smul] at h
  have hy : y' = c * y := mul_left_cancel₀ (ofReal_ne_zero.2 hs) (by linear_combination h.2)
  have hx : Complex.exp (θ' * I) = c * Complex.exp (θ * I) := by
    linear_combination h.1 + (κ : ℂ) * hy
  have hc1 : c = 1 := by
    have := congrArg (‖·‖) hx
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hc.le, mul_one] at this
    exact this.symm
  subst hc1
  simp only [Complex.ofReal_one, one_mul] at hy hx
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hx
  refine ⟨hy, j, ?_⟩
  have := congrArg Complex.im hj
  simpa using this

/-- The velocity of a sheared point is not a multiple of its position. -/
theorem shearPoint_deriv_ne {κ s : ℝ} (hs : s ≠ 0) {P : ℝ} (hP : P ≠ 0) (θ : ℝ) (y y' : ℂ)
    (c : ℝ) : (Complex.exp (θ * I) * (P * I) - κ * y', (s : ℂ) * y') ≠ c • shearPoint κ s θ y := by
  intro h
  simp only [shearPoint, Prod.smul_mk, Prod.mk.injEq, Complex.real_smul] at h
  have hy : y' = c * y := mul_left_cancel₀ (ofReal_ne_zero.2 hs) (by linear_combination h.2)
  have hx : Complex.exp (θ * I) * (P * I - c) = 0 := by linear_combination h.1 + (κ : ℂ) * hy
  have := congrArg Complex.im ((mul_eq_zero.1 hx).resolve_left (Complex.exp_ne_zero _))
  simp [hP] at this

/-- A group of strands sheared, along the component of `a`. -/
theorem hasDerivAt_shearPoint (hY : IsPlaneLoop π Y) (κ s P : ℝ) (a : Fin n) (t : ℝ) :
    HasDerivAt (fun t => shearPoint κ s (P * t) (Y a (P * t)))
      (Complex.exp ((P * t : ℝ) * I) * (P * I) - κ * deriv (fun t => Y a (P * t)) t,
        (s : ℂ) * deriv (fun t => Y a (P * t)) t) t := by
  have hy : HasDerivAt (fun t => Y a (P * t)) (deriv (fun t => Y a (P * t)) t) t :=
    (((hY.contDiff a).comp (contDiff_const.mul contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((P * t : ℝ) * I))
      (Complex.exp ((P * t : ℝ) * I) * (P * I)) t := by
    have h := (((hasDerivAt_id t).const_mul P).ofReal_comp.mul_const I).cexp
    simpa using h
  exact (he.sub (hy.const_mul _)).prodMk (hy.const_mul _)

/-- A loop after `j` full turns. -/
theorem IsPlaneLoop.shift_int {A : Type*} {ρ : Equiv.Perm A} {Z : A → ℝ → ℂ}
    (hZ : IsPlaneLoop ρ Z) (j : ℤ) (a : A) (θ : ℝ) :
    Z a (θ + j * (2 * Real.pi)) = Z ((ρ ^ j) a) θ :=
  Complex.ext (Braid.shift_int_mul (f := fun a θ => (Z a θ).re) (fun a θ => by simp only [hZ.shift])
      j a θ)
    (Braid.shift_int_mul (f := fun a θ => (Z a θ).im) (fun a θ => by simp only [hZ.shift]) j a θ)

/-- The strands of a component come back after as many turns as its cycle is long. -/
theorem shearPoint_periodic (hY : IsPlaneLoop π Y) (κ s : ℝ) (a : Fin n) :
    Function.Periodic (fun t => shearPoint κ s (Function.minimalPeriod π a * t)
      (Y a (Function.minimalPeriod π a * t))) (2 * Real.pi) := fun t => by
  have e : (Function.minimalPeriod π a : ℝ) * (t + 2 * Real.pi) =
      Function.minimalPeriod π a * t +
        ((Function.minimalPeriod π a : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  have hfix : (π ^ (Function.minimalPeriod π a : ℤ)) a = a := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  simp only [shearPoint, e, hY.shift_int, hfix]
  congr 2
  rw [show (((Function.minimalPeriod π a : ℝ) * t +
      ((Function.minimalPeriod π a : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
      ((Function.minimalPeriod π a : ℝ) * t : ℝ) * I +
        (Function.minimalPeriod π a : ℤ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Strands of a group which meet at one point of the sphere lie on one component, at parameters
which differ by whole periods. -/
theorem eq_of_shearPoint_eq (hY : IsPlaneLoop π Y) {b : Fin k → Fin n}
    (hb : ∀ a, ∃! c : Fin k, π.SameCycle (b c) a) {κ s : ℝ} (hs : s ≠ 0) {c : ℝ} (hc : 0 < c)
    {i i' : Fin k} {t t' : ℝ}
    (h : shearPoint κ s (Function.minimalPeriod π (b i') * t')
          (Y (b i') (Function.minimalPeriod π (b i') * t')) =
      c • shearPoint κ s (Function.minimalPeriod π (b i) * t)
          (Y (b i) (Function.minimalPeriod π (b i) * t))) :
    i = i' ∧ ∃ j : ℤ, t - t' = j * (2 * Real.pi) := by
  obtain ⟨hy, j, hj⟩ := shearPoint_smul_inj hs hc h
  rw [hj, hY.shift_int] at hy
  have hcyc := hY.injective _ _ _ hy
  obtain ⟨c₀, -, huniq⟩ := hb (b i)
  obtain rfl : i = i' := (huniq i Equiv.Perm.SameCycle.rfl).trans (huniq i' ⟨j, hcyc⟩).symm
  obtain ⟨q, hq⟩ := Braid.ClosedBraid.minimalPeriod_dvd_of_zpow_apply π (b i) hcyc
  refine ⟨rfl, -q, ?_⟩
  have hP : (0 : ℝ) < Function.minimalPeriod π (b i) := Nat.cast_pos.2
    (ClosedBraid.minimalPeriod_pos π (b i))
  apply mul_left_cancel₀ hP.ne'
  rw [hq] at hj
  push_cast at hj ⊢
  linear_combination -hj

/-- The inequality which keeps sheared points of the two groups apart. -/
theorem sq_mul_lt_mul_sub {a b ε τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hab : a * b < 1) (hεa : ε * a < 1) (hεb : ε * b < 1) :
    ((1 - τ) + τ * (ε / 2)) ^ 2 * (a * b) <
      (1 - τ * (ε / 2) * a) * (1 - τ * (ε / 2) * b) := by
  obtain ⟨h0, h1⟩ := hτ
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hm : ε / 2 * (a * b) < 1 / 2 := by
    by_contra hcon
    have h2 : 1 / 4 ≤ (ε / 2 * (a * b)) ^ 2 := by nlinarith
    nlinarith [mul_lt_mul'' hεa hεb (mul_nonneg hε ha) (mul_nonneg hε hb), mul_nonneg hε hab0]
  have hu : ε / 2 * a * (ε / 2 * b) < 1 / 4 := by
    nlinarith [mul_lt_mul'' hεa hεb (mul_nonneg hε ha) (mul_nonneg hε hb)]
  have hr : ((1 - τ) + τ / 2) ^ 2 ≤ (1 - τ * (ε / 2) * a) * (1 - τ * (ε / 2) * b) := by
    have ea : (1 - τ) + τ / 2 ≤ 1 - τ * (ε / 2) * a := by nlinarith
    have eb : (1 - τ) + τ / 2 ≤ 1 - τ * (ε / 2) * b := by nlinarith
    rw [sq]
    exact mul_le_mul ea eb (by linarith) (by linarith)
  refine lt_of_lt_of_le ?_ hr
  rcases h1.lt_or_eq with h1' | rfl
  · nlinarith [mul_pos (mul_pos (sub_pos.2 h1') (sub_pos.2 h1')) (sub_pos.2 hab),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0) (sub_nonneg.2 hm.le),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hu.le)]
  · nlinarith

/-- The shear of the isotopy at the time `u`. -/
def shearAmount (ε u : ℝ) : ℝ := Real.smoothTransition u * (ε / 2)

/-- The scale of the isotopy at the time `u`. -/
def shearScale (ε u : ℝ) : ℝ := (1 - Real.smoothTransition u) + Real.smoothTransition u * (ε / 2)

/-- The scale of the isotopy is positive. -/
theorem shearScale_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < shearScale ε u := by
  rcases (Real.smoothTransition.le_one u).lt_or_eq with h | h
  · have := Real.smoothTransition.nonneg u
    unfold shearScale
    nlinarith
  · simp only [shearScale, h]
    linarith

/-- One component at the time `u` of the isotopy, before the rotation. -/
def pairCurve (π : Equiv.Perm (Fin n)) (Y : Fin n → ℝ → ℂ) (b : Fin k → Fin n) (ε u : ℝ) (i : Fin k)
    (t : ℝ) : ℂ × ℂ :=
  shearPoint (shearAmount ε u) (shearScale ε u) (Function.minimalPeriod π (b i) * t)
    (Y (b i) (Function.minimalPeriod π (b i) * t))

variable {b : Fin k → Fin n} {b' : Fin l → Fin m} {ε : ℝ}

/-- The first coordinate of a component stays away from zero. -/
theorem norm_fst_pairCurve (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1) (u : ℝ) (i : Fin k) (t : ℝ) :
    1 - shearAmount ε u * ‖Y (b i) (Function.minimalPeriod π (b i) * t)‖ ≤
        ‖(pairCurve π Y b ε u i t).1‖ ∧
      0 < 1 - shearAmount ε u * ‖Y (b i) (Function.minimalPeriod π (b i) * t)‖ := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  have hy := hεY (b i) (Function.minimalPeriod π (b i) * t)
  refine ⟨?_, by unfold shearAmount; nlinarith [norm_nonneg (Y (b i)
    (Function.minimalPeriod π (b i) * t))]⟩
  have := norm_sub_norm_le (Complex.exp ((Function.minimalPeriod π (b i) * t : ℝ) * I))
    ((shearAmount ε u : ℂ) * Y (b i) (Function.minimalPeriod π (b i) * t))
  rwa [Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by unfold shearAmount; positivity)] at this

/-- A component does not pass through the origin. -/
theorem pairCurve_ne_zero (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1) (u : ℝ) (i : Fin k) (t : ℝ) :
    pairCurve π Y b ε u i t ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := norm_fst_pairCurve (π := π) (b := b) hε hεY u i t
  rw [h, Prod.fst_zero, norm_zero] at h1
  linarith

/-- A component is smooth in time and parameter. -/
theorem contDiff_pairCurve (hY : IsPlaneLoop π Y) (i : Fin k) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => pairCurve π Y b ε p.1 i p.2 := by
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Function.minimalPeriod π (b i) : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  have hy := (hY.contDiff (b i)).comp hP
  exact (((ofRealCLM.contDiff.comp hP).mul contDiff_const).cexp.sub
    ((ofRealCLM.contDiff.comp (hτ.mul contDiff_const)).mul hy)).prodMk
    ((ofRealCLM.contDiff.comp ((contDiff_const.sub hτ).add (hτ.mul contDiff_const))).mul hy)

/-- The velocity of a component is no multiple of its position. -/
theorem exists_hasDerivAt_pairCurve (hY : IsPlaneLoop π Y) (hε : 0 < ε) (u : ℝ) (i : Fin k)
    (t : ℝ) : ∃ q, HasDerivAt (pairCurve π Y b ε u i) q t ∧
      ∀ c : ℝ, q ≠ c • pairCurve π Y b ε u i t :=
  ⟨_, hasDerivAt_shearPoint hY _ _ _ _ _, fun c => shearPoint_deriv_ne (shearScale_pos hε u).ne'
    (Nat.cast_ne_zero.2 (ClosedBraid.minimalPeriod_pos π (b i)).ne') _ _ _ c⟩

/-- The curves of the two groups, the second with its coordinates exchanged. -/
def pairCurves (π : Equiv.Perm (Fin n)) (π' : Equiv.Perm (Fin m)) (Y : Fin n → ℝ → ℂ)
    (Y' : Fin m → ℝ → ℂ) (b : Fin k → Fin n) (b' : Fin l → Fin m) (ε u : ℝ) :
    Fin (k + l) → ℝ → ℂ × ℂ :=
  Fin.append (pairCurve π Y b ε u) fun i t => (pairCurve π' Y' b' ε u i t).swap

/-- The components of both groups avoid the origin. -/
theorem pairCurves_ne_zero (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1)
    (hεY' : ∀ a θ, ε * ‖Y' a θ‖ < 1) (u : ℝ) (i : Fin (k + l)) (t : ℝ) :
    pairCurves π π' Y Y' b b' ε u i t ≠ 0 := by
  induction i using Fin.addCases with
  | left i => simpa [pairCurves] using pairCurve_ne_zero hε hεY u i t
  | right i =>
    simp only [pairCurves, Fin.append_right, ne_eq]
    exact fun h => pairCurve_ne_zero (π := π') (b := b') hε hεY' u i t
      (Prod.swap_injective (h.trans Prod.swap_zero.symm))

/-- Components of the two groups do not share a ray. -/
theorem pairCurve_ne_smul_swap (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1)
    (hεY' : ∀ a θ, ε * ‖Y' a θ‖ < 1) (hlt : ∀ a θ c θ', ‖Y a θ‖ * ‖Y' c θ'‖ < 1) (u : ℝ) (i : Fin k)
    (j : Fin l) (x y c : ℝ) (hc : 0 < c) :
    (pairCurve π' Y' b' ε u j y).swap ≠ c • pairCurve π Y b ε u i x := by
  intro he
  obtain ⟨h1, -⟩ := norm_fst_pairCurve (π := π) (b := b) hε hεY u i x
  obtain ⟨h2, h2'⟩ := norm_fst_pairCurve (π := π') (b := b') hε hεY' u j y
  have e1 := congrArg (fun q : ℂ × ℂ => ‖q.1‖) he
  have e2 := congrArg (fun q : ℂ × ℂ => ‖q.2‖) he
  simp only [Prod.fst_swap, Prod.snd_swap, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_of_nonneg hc.le] at e1 e2
  have key := sq_mul_lt_mul_sub (norm_nonneg _) (norm_nonneg _) hε.le
    (τ := Real.smoothTransition u)
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    (hlt (b i) (Function.minimalPeriod π (b i) * x) (b' j) (Function.minimalPeriod π' (b' j) * y))
    (hεY _ _) (hεY' _ _)
  set A := ‖(pairCurve π Y b ε u i x).1‖
  set B := ‖(pairCurve π' Y' b' ε u j y).1‖
  simp only [pairCurve, shearPoint, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (shearScale_pos hε u).le] at e1 e2
  have hAB : A * B = shearScale ε u ^ 2 * (‖Y (b i) (Function.minimalPeriod π (b i) * x)‖ *
      ‖Y' (b' j) (Function.minimalPeriod π' (b' j) * y)‖) := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination B * (-e1) +
      (shearScale ε u * ‖Y' (b' j) (Function.minimalPeriod π' (b' j) * y)‖) * e2
  have h3 := mul_le_mul h1 h2 h2'.le (norm_nonneg _)
  rw [hAB] at h3
  simp only [shearAmount, shearScale] at key h3
  linarith

/-- **A link in the two solid tori about the Hopf circles is a closed braid.**  The components of
the first group are swept in the angle of the first coordinate, those of the second group in the
angle of the second, and the products of their heights stay below `1`. -/
theorem exists_isClosure_of_hopfPair (hY : IsPlaneLoop π Y) (hY' : IsPlaneLoop π' Y')
    (hlt : ∀ a θ c θ', ‖Y a θ‖ * ‖Y' c θ'‖ < 1)
    (hb : ∀ a, ∃! c : Fin k, π.SameCycle (b c) a)
    (hb' : ∀ a, ∃! c : Fin l, π'.SameCycle (b' c) a) (hε : 0 < ε)
    (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1) (hεY' : ∀ a θ, ε * ‖Y' a θ‖ < 1) {β : BraidGroup (n + m)}
    (hβ : HasPlaneBraid (sideEquiv π π') (hopfLoop 1 ε Y Y') β)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + l))
    (hL : ∀ i t, (L (Fin.castAdd l i) t : EuclideanSpace ℝ (Fin 4)) =
      sphereRay (Complex.exp ((Function.minimalPeriod π (b i) * t : ℝ) * I),
        Y (b i) (Function.minimalPeriod π (b i) * t)))
    (hL' : ∀ i t, (L (Fin.natAdd k i) t : EuclideanSpace ℝ (Fin 4)) =
      sphereRay (Y' (b' i) (Function.minimalPeriod π' (b' i) * t),
        Complex.exp ((Function.minimalPeriod π' (b' i) * t : ℝ) * I))) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + l),
      IsClosure β K ∧ L.Equivalent K.toSphere := by
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  set w : ℂ × ℂ := ((r : ℂ), -(r : ℂ)) with hwdef
  have hr0 : 0 < r := by positivity
  have hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1 := by
    simp only [hwdef, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr, inv_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  set R := pairCurves π π' Y Y' b b' ε with hR
  have hinv : ∀ q q' : ℂ × ℂ, rotate w q = rotate w q' → q = q' := fun q q' h => by
    rw [← unrotate_rotate hw q, h, unrotate_rotate hw]
  have hne : ∀ u i t, rotate w (R u i t) ≠ 0 := fun u i t h =>
    pairCurves_ne_zero hε hεY hεY' u i t (hinv _ 0 (h.trans (map_zero (rotate w)).symm))
  have hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => sphereRay (rotate w (R p.1 i p.2)) := fun i => by
    refine contDiff_sphereRay_rotate w (q := fun p : ℝ × ℝ => R p.1 i p.2) ?_ fun p => hne p.1 i p.2
    induction i using Fin.addCases with
    | left i => simpa [hR, pairCurves] using contDiff_pairCurve hY i
    | right i =>
      simp only [hR, pairCurves, Fin.append_right]
      exact (contDiff_pairCurve hY' i).snd.prodMk (contDiff_pairCurve hY' i).fst
  have hper : ∀ u i, Function.Periodic (R u i) (2 * Real.pi) := by
    intro u i
    induction i using Fin.addCases with
    | left i =>
      simp only [hR, pairCurves, Fin.append_left]
      exact shearPoint_periodic hY _ _ (b i)
    | right i =>
      simp only [hR, pairCurves, Fin.append_right]
      exact fun t => congrArg Prod.swap (shearPoint_periodic hY' _ _ (b' i) t)
  have hder : ∀ u i t, deriv (fun t => sphereRay (rotate w (R u i t))) t ≠ 0 := by
    intro u i t
    obtain ⟨q', hq', hq''⟩ : ∃ q', HasDerivAt (R u i) q' t ∧ ∀ c : ℝ, q' ≠ c • R u i t := by
      induction i using Fin.addCases with
      | left i =>
        simpa [hR, pairCurves] using exists_hasDerivAt_pairCurve hY hε u i t
      | right i =>
        obtain ⟨q, hq, hqc⟩ := exists_hasDerivAt_pairCurve (b := b') hY' hε u i t
        simp only [hR, pairCurves, Fin.append_right]
        exact ⟨(q.2, q.1), ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq).prodMk
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq),
          fun c h => hqc c (by simpa using congrArg Prod.swap h)⟩
    exact deriv_sphereRay_rotate_ne_zero hw hq' (hne u i t) hq''
  have hinj : ∀ u i j x y, sphereRay (rotate w (R u i x)) = sphereRay (rotate w (R u j y)) →
      i = j ∧ ∃ q : ℤ, x - y = q * (2 * Real.pi) := by
    intro u i j x y h
    obtain ⟨c, hc, hcq⟩ := exists_smul_of_sphereRay_eq (hne u i x) (hne u j y) h
    have he : R u j y = c • R u i x := by
      rw [← Complex.coe_smul c, ← map_smul (rotate w)] at hcq
      rw [hinv _ _ hcq, Complex.coe_smul]
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [hR, pairCurves, Fin.append_left] at he
        obtain ⟨rfl, hq⟩ := eq_of_shearPoint_eq hY hb (shearScale_pos hε u).ne' hc he
        exact ⟨rfl, hq⟩
      | right j =>
        simp only [hR, pairCurves, Fin.append_left, Fin.append_right] at he
        exact absurd he (pairCurve_ne_smul_swap hε hεY hεY' hlt u i j x y c hc)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [hR, pairCurves, Fin.append_left, Fin.append_right] at he
        exact absurd (by rw [he, inv_smul_smul₀ hc.ne'])
          (pairCurve_ne_smul_swap hε hεY hεY' hlt u j i y x c⁻¹ (inv_pos.2 hc))
      | right j =>
        simp only [hR, pairCurves, Fin.append_right] at he
        obtain ⟨rfl, hq⟩ := eq_of_shearPoint_eq hY' hb' (shearScale_pos hε u).ne' hc
          (Prod.swap_injective (he.trans rfl))
        exact ⟨rfl, hq⟩
  have hGu : ∀ u i, ContDiff ℝ ∞ fun t => sphereRay (rotate w (R u i t)) := fun u i => by
    have hu : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    have h := ContDiff.comp (hG i) hu
    exact h
  let G : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + l) := fun u =>
    Knot.Link.ofSphereCurve (fun i t => sphereRay (rotate w (R u i t)))
      (hGu u)
      (fun i t => mem_sphere_zero_iff_norm.2 (norm_sphereRay (hne u i t)))
      (fun i t => by simp only [hper u i t]) (hder u) (hinj u)
  have hiso : (G 0).IsotopicB (G 1) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact ⟨G, fun i => Manifold.contMDiff_sphere_prod_of_contDiff (hG i) fun p =>
      mem_sphere_zero_iff_norm.2 (norm_sphereRay (hne p.1 i p.2)), rfl, rfl⟩
  have hend : (G 0).Equivalent L := equivalent_of_rotate hw L (G 0) fun i t => by
    induction i using Fin.addCases with
    | left i =>
      rw [hL, ← sphereRay_rotate hw]
      simp [G, hR, pairCurves, pairCurve, shearAmount, shearScale, shearPoint]
    | right i =>
      rw [hL', ← sphereRay_rotate hw]
      simp [G, hR, pairCurves, pairCurve, shearAmount, shearScale, shearPoint]
  have hlt1 : ∀ v, ‖diskPoint 1 v‖ < 1 := fun v => by
    have h := norm_diskPoint_one_sq v
    have h' : ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    nlinarith [norm_nonneg (diskPoint 1 v)]
  obtain ⟨hloop, hbraid⟩ := hβ.hopfLoop_disk hY hY' hε hεY hεY'
  obtain ⟨K, hK, hKL⟩ := exists_isClosure_of_sweep hloop (fun a θ => hlt1 _) hbraid
    (AnnulusClosure.existsUnique_sameCycle_side hb hb') (G 1) fun i t => by
      rw [← sphereRay_exp]
      show sphereRay (rotate w (R 1 i t)) = _
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left, AnnulusClosure.period_castAdd]
        refine (congrArg sphereRay ?_).trans (sphereRay_smul hr0 _)
        simp only [hR, pairCurves, Fin.append_left]
        simp only [pairCurve, shearAmount, shearScale, shearPoint,
          Real.smoothTransition.one, hopfLoop, Fin.append_left, rotate_apply, hwdef,
          map_neg, Complex.conj_ofReal,
          Prod.smul_mk, Complex.real_smul]
        refine Prod.ext ?_ ?_ <;> push_cast <;> ring
      | right i =>
        rw [Fin.append_right, AnnulusClosure.period_natAdd]
        refine (congrArg sphereRay ?_).trans (sphereRay_smul hr0 _)
        simp only [hR, pairCurves, Fin.append_right]
        simp only [pairCurve, shearAmount, shearScale, shearPoint,
          Real.smoothTransition.one, hopfLoop, Fin.append_right, rotate_apply, hwdef,
          map_neg, Complex.conj_ofReal,
          Prod.smul_mk, Complex.real_smul, Prod.fst_swap, Prod.snd_swap]
        refine Prod.ext ?_ ?_ <;> push_cast <;> ring
  exact ⟨K, hK, hKL ▸ hend.symm.trans hiso.equivalent⟩

