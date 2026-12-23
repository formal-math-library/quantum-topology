import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The thickened torus around the core of a solid torus

The thickened torus is carried onto the complement of the core of the open solid torus, the height
going to the distance from the core so that greater heights lie nearer the core, and preserving the
orientation. The upper half of the thickened torus is carried into a tube about the core, which is
again a copy of the solid torus.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

open Skein (thickeningOrientation)

/-- The distance from the core at a height: it decreases from infinity to zero, and its values at
`h` and at `1 - h` are inverse to each other. -/
def shellRadius (h : ℝ) : ℝ := √((1 - h) / h)

/-- The radius of the shell is positive. -/
lemma shellRadius_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < shellRadius h :=
  Real.sqrt_pos.2 (div_pos (sub_pos.2 hh.2) hh.1)

/-- Different heights have different radii. -/
lemma shellRadius_injOn {h h' : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h' ∈ Ioo (0 : ℝ) 1)
    (e : shellRadius h = shellRadius h') : h = h' := by
  have := (Real.sqrt_inj (div_pos (sub_pos.2 hh.2) hh.1).le
    (div_pos (sub_pos.2 hh'.2) hh'.1).le).1 e
  rw [div_eq_div_iff hh.1.ne' hh'.1.ne'] at this
  linarith

/-- The radius of the shell is smooth in the height. -/
lemma contDiffAt_shellRadius {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ shellRadius h :=
  ((contDiffAt_const.sub contDiffAt_id).div contDiffAt_id hh.1.ne').sqrt
    (div_pos (sub_pos.2 hh.2) hh.1).ne'

/-- The radius of the shell as an exponential. -/
lemma shellRadius_eq_exp {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    shellRadius h = Real.exp ((Real.log (1 - h) - Real.log h) / 2) := by
  rw [shellRadius, ← Real.log_div (sub_pos.2 hh.2).ne' hh.1.ne', ← Real.log_sqrt
    (div_pos (sub_pos.2 hh.2) hh.1).le, Real.exp_log (Real.sqrt_pos.2
      (div_pos (sub_pos.2 hh.2) hh.1))]

/-- The shell: the point `(x, h)` of the thickened torus goes to the angle `x.1` along the core
and the point of direction `x.2` at the distance `shellRadius h` from it. -/
def shell (p : Torus × openUnitInterval) : Circle × ℂ :=
  (p.1.1, shellRadius p.2 • (p.1.2 : ℂ))

/-- The shell is smooth. -/
lemma contMDiff_shell :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ shell := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine (contMDiff_fst.comp contMDiff_fst).prodMk (fun p => ?_)
  have hv : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 1) ∞
      fun q : Torus × openUnitInterval => q.1.2 := contMDiff_snd.comp contMDiff_fst
  have hu : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      fun q : Torus × openUnitInterval => (q.2 : ℝ) := contMDiff_subtype_val.comp contMDiff_snd
  have hρ : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : Torus × openUnitInterval => shellRadius q.2) p :=
    ContMDiffAt.comp (g := shellRadius) (f := fun q : Torus × openUnitInterval => (q.2 : ℝ)) p
      (contDiffAt_shellRadius p.2.2).contMDiffAt (hu p)
  exact hρ.smul ((contMDiff_coe_sphere.comp hv) p)

/-- The distance of the shell from the core is the radius at the height. -/
lemma norm_shell_snd (p : Torus × openUnitInterval) : ‖(shell p).2‖ = shellRadius p.2 := by
  simp [shell, Circle.norm_coe, abs_of_pos (shellRadius_pos p.2.2)]

/-- The shell is injective. -/
lemma shell_injective : Function.Injective shell := by
  intro p q h
  have hh : p.2 = q.2 := Subtype.ext <| shellRadius_injOn p.2.2 q.2.2 <| by
    rw [← norm_shell_snd, ← norm_shell_snd, h]
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [shell, hh] at h₁ h₂
  refine Prod.ext (Prod.ext h₁ (Subtype.ext ?_)) hh
  exact smul_right_injective ℂ (shellRadius_pos q.2.2).ne' h₂

/-- The shell is onto the complement of the core. -/
lemma range_shell : range shell = {x | x.2 ≠ 0} := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨p, rfl⟩
    exact norm_ne_zero_iff.1 (norm_shell_snd p ▸ (shellRadius_pos p.2.2).ne')
  · have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx
    refine ⟨((x.1, LensGluing.phase x.2), ⟨(1 + ‖x.2‖ ^ 2)⁻¹, by positivity,
      inv_lt_one_of_one_lt₀ (by nlinarith)⟩), Prod.ext rfl ?_⟩
    have e : shellRadius (1 + ‖x.2‖ ^ 2)⁻¹ = ‖x.2‖ := by
      rw [shellRadius, show (1 - (1 + ‖x.2‖ ^ 2)⁻¹) / (1 + ‖x.2‖ ^ 2)⁻¹ = ‖x.2‖ ^ 2 by
        field_simp; ring, Real.sqrt_sq hr.le]
    simp only [shell, e]
    rw [Complex.real_smul]
    have := LensGluing.phase_mul_norm x.2
    rwa [mul_comm] at this

/-- The coordinates `(angle along the core, logarithm of the distance, angle about the core)` of
the shell in angle coordinates. -/
def shellCoord (p : (ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  (p.1.1, (((Real.log (1 - p.2) - Real.log p.2) / 2 : ℝ) : ℂ) + (p.1.2 : ℂ) * Complex.I)

/-- The shell in angle coordinates. -/
lemma shell_angleCover (v : ℝ × ℝ) (h : openUnitInterval) :
    shell (Skein.Torus.angleCover (v, h)) = cover (LensGluing.polar (shellCoord (v, h))) := by
  refine Prod.ext ?_ ?_
  · simp [shell, Skein.Torus.angleCover, Skein.Torus.angleMap, cover, LensGluing.polar, shellCoord]
  · simp only [shell, Skein.Torus.angleCover, Skein.Torus.angleMap, cover, LensGluing.polar,
      shellCoord, Prod.map, id, Complex.exp_add, ← Complex.ofReal_exp, ← shellRadius_eq_exp h.2]
    rw [Complex.real_smul]
    simp [Circle.coe_exp]

/-- The shell in angle coordinates is differentiable. -/
lemma differentiableAt_shellCoord {v : ℝ × ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ shellCoord (v, r) := by
  have h1 := (sub_pos.2 hr.2).ne'
  have h2 := hr.1.ne'
  unfold shellCoord
  fun_prop (disch := assumption)

/-- A linear map from angle coordinates and height to the cover preserves the orientations if the
images of the three coordinate vectors have positive determinant. -/
lemma preservesOrientation_cover_of_det (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ × ℂ)
    (h : 0 < Matrix.det !![(D ((1, 0), 0)).1, (D ((0, 1), 0)).1, (D ((0, 0), 1)).1;
      (D ((1, 0), 0)).2.re, (D ((0, 1), 0)).2.re, (D ((0, 0), 1)).2.re;
      (D ((1, 0), 0)).2.im, (D ((0, 1), 0)).2.im, (D ((0, 0), 1)).2.im]) :
    PreservesOrientation D (prodOrientation Skein.Torus.planeOrientation realOrientation)
      coverOrientation := by
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h3 : finrank ℝ (ℝ × ℂ) = finrank ℝ ((ℝ × ℝ) × ℝ) := by simp
  let B₂ := (Basis.finTwoProd ℝ).reindex (finCongr h2.symm)
  let B₁ := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b := (B₂.prod B₁).reindex (prodFrameEquiv (ℝ × ℝ) ℝ)
  have hb : (b : _ → (ℝ × ℝ) × ℝ) = prodFrame B₂ B₁ := by
    funext i
    obtain ⟨j, rfl⟩ := (prodFrameEquiv (ℝ × ℝ) ℝ).surjective i
    rcases j with j | j <;> simp [b, prodFrame]
  rw [Skein.Torus.planeOrientation, realOrientation, coverOrientation, Basis.orientation,
    Basis.orientation, Basis.orientation, prodOrientation_rayOfNeZero,
    preservesOrientation_rayOfNeZero_iff _ _ h3 b, hb, prodForm_apply, Basis.det_self,
    Basis.det_self, one_mul, one_mul, Basis.det_reindex, Basis.det_apply]
  have key : ∀ (k : Fin 3) (j : Fin (finrank ℝ (ℝ × ℝ)) ⊕ Fin (finrank ℝ ℝ)),
      (prodFrameEquiv (ℝ × ℝ) ℝ j : ℕ) = (k : ℕ) →
      (frameMap D h3 (prodFrame B₂ B₁) ∘ finCongr finrank_cover.symm) k =
        D (Sum.elim (fun i => (B₂ i, 0)) (fun l => (0, B₁ l)) j) := fun k j hj => by
    simp only [Function.comp_apply, frameMap, prodFrame]
    congr 2
    exact (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [hj]))
  have hv : frameMap D h3 (prodFrame B₂ B₁) ∘ finCongr finrank_cover.symm =
      ![D ((1, 0), 0), D ((0, 1), 0), D ((0, 0), 1)] := by
    funext k
    revert k
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [key 0 (.inl (Fin.cast h2.symm 0)) (by simp [prodFrameEquiv])]
      simp [B₂]
    · rw [show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl,
        key 1 (.inl (Fin.cast h2.symm 1)) (by simp [prodFrameEquiv])]
      simp [B₂]
    · rw [show Fin.succ (1 : Fin 2) = (2 : Fin 3) from rfl,
        key 2 (.inr (Fin.cast (finrank_self ℝ).symm 0)) (by simp [prodFrameEquiv, h2])]
      simp [B₁]
      rfl
  refine lt_of_lt_of_eq h (congrArg Matrix.det ?_)
  ext i k
  rw [Basis.toMatrix_apply]
  simp only [hv]
  fin_cases i <;> fin_cases k <;> simp [coverBasis]

/-- The shell in angle coordinates preserves the orientation. -/
lemma preservesOrientationAt_shellCoord (v : ℝ × ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    PreservesOrientationAt (Skein.Torus.planeManifoldOrientation.prod ManifoldOrientation.real)
      coverManifoldOrientation shellCoord (v, r) := by
  show PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) shellCoord
    (v, r)).toLinearMap (prodOrientation Skein.Torus.planeOrientation realOrientation)
      coverOrientation
  rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  have hlog : HasDerivAt (fun t : ℝ => (Real.log (1 - t) - Real.log t) / 2)
      ((-(1 - r)⁻¹ - r⁻¹) / 2) r := by
    have h1 := ((hasDerivAt_id r).const_sub 1).log (sub_pos.2 hr.2).ne'
    exact ((h1.sub (Real.hasDerivAt_log hr.1.ne')).div_const 2).congr_deriv
      (by simp [div_eq_inv_mul])
  have hd : HasFDerivAt shellCoord
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (Complex.ofRealCLM.comp (((-(1 - r)⁻¹ - r⁻¹) / 2) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) +
          Complex.I • Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))) (v, r) := by
    refine (hasFDerivAt_fst.comp (v, r) hasFDerivAt_fst).prodMk (HasFDerivAt.add
      (f := fun p : (ℝ × ℝ) × ℝ => (((Real.log (1 - p.2) - Real.log p.2) / 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.hasFDerivAt.comp (v, r) ?_) ?_)
    · exact hlog.comp_hasFDerivAt (v, r)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (p := (v, r)))
    · exact ((Complex.ofRealCLM.hasFDerivAt.comp (v, r) (hasFDerivAt_snd.comp (v, r)
        hasFDerivAt_fst)).mul_const Complex.I)
  rw [hd.fderiv]
  refine preservesOrientation_cover_of_det _ ?_
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, c < 0 ∧ (-(1 - r)⁻¹ - r⁻¹) / 2 = c :=
    ⟨_, by linarith [inv_pos.2 (sub_pos.2 hr.2), inv_pos.2 hr.1], rfl⟩
  rw [hc']
  simp [Matrix.det_fin_three]
  linarith

/-- The shell preserves the orientation of the thickened torus. -/
theorem isOrientationPreserving_shell :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation) orientation shell := by
  rintro ⟨z, h⟩
  obtain ⟨v, rfl⟩ : ∃ v, Skein.Torus.angleMap 1 v = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [Skein.Torus.angleMap, Circle.exp_arg])
      (by simp [Skein.Torus.angleMap, Circle.exp_arg])⟩
  have hval : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
      (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Subtype.val : openUnitInterval → ℝ)) :=
    contMDiff_id.prodMap contMDiff_subtype_val
  have hk : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) shellCoord (v, (h : ℝ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (differentiableAt_shellCoord h.2).mdifferentiableAt
  refine PreservesOrientationAt.of_comp_right (f := Skein.Torus.angleCover) (x := (v, h))
    (o := thickeningOrientation Skein.Torus.planeManifoldOrientation)
    (Skein.Torus.isOrientationPreserving_angleCover (v, h)) ?_
    (contMDiff_shell.mdifferentiableAt (by simp))
    (Skein.Torus.contMDiff_angleCover.mdifferentiableAt (by simp))
  rw [show shell ∘ Skein.Torus.angleCover = (cover ∘ LensGluing.polar) ∘ (shellCoord ∘
    Prod.map id Subtype.val) from funext fun p => shell_angleCover p.1 p.2]
  refine PreservesOrientationAt.comp (g := cover ∘ LensGluing.polar)
    (o' := coverManifoldOrientation) (LensGluing.preserves_cover_polar _) ?_
    ((contMDiff_cover.comp LensGluing.contMDiff_polar).mdifferentiableAt (by simp))
    (hk.comp (v, h) (hval.mdifferentiableAt (by simp)))
  refine PreservesOrientationAt.comp (preservesOrientationAt_shellCoord v h.2) ?_ hk
    (hval.mdifferentiableAt (by simp))
  exact (isOrientationPreserving_id Skein.Torus.planeManifoldOrientation).prodMap
    (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real openUnitInterval)
    mdifferentiable_id (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (v, h)

/-- The contraction of the solid torus into the tube of radius one about its core which the
shell conjugates to the passage to the upper half. -/
def tube (x : Circle × ℂ) : Circle × ℂ := (x.1, (√(‖x.2‖ ^ 2 + 2))⁻¹ • x.2)

/-- The contraction of the plane in `tube`. -/
def tubeFactor (z : ℂ) : ℂ := (√(‖z‖ ^ 2 + 2))⁻¹ • z

/-- The contraction of the plane is smooth. -/
lemma contDiff_tubeFactor : ContDiff ℝ ∞ tubeFactor :=
  ((((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun z => (by positivity)).inv
    fun z => (by positivity)).smul contDiff_id

/-- The tube is smooth. -/
lemma contMDiff_tube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ tube :=
  contMDiff_fst.prodMk (contDiff_tubeFactor.contMDiff.comp contMDiff_snd)

/-- The tube has radius one. -/
lemma norm_tube_snd_lt_one (x : Circle × ℂ) : ‖(tube x).2‖ < 1 := by
  have h : 0 < √(‖x.2‖ ^ 2 + 2) := by positivity
  rw [tube, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_eq_div, div_lt_one h]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The contraction of the plane is injective. -/
lemma tubeFactor_injective : Function.Injective tubeFactor := by
  intro z w h
  have hn := congrArg norm h
  simp only [tubeFactor, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have e : ‖z‖ = ‖w‖ := by
    have h2 := congrArg (fun t => t ^ 2) hn
    simp only [mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2 + 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 + 2)] at h2
    field_simp at h2
    nlinarith [norm_nonneg z, norm_nonneg w]
  simp only [tubeFactor, e] at h
  exact smul_right_injective ℂ (inv_ne_zero (by positivity)) h

/-- The tube is injective. -/
lemma tube_injective : Function.Injective tube := fun x y h =>
  Prod.ext (show (tube x).1 = (tube y).1 by rw [h])
    (tubeFactor_injective (show (tube x).2 = (tube y).2 by rw [h]))

/-- The determinant of a multiple of the identity plus a projection on a vector. -/
lemma det_smul_id_add_smulRight (a b : ℝ) (z : ℂ) :
    LinearMap.det (a • ContinuousLinearMap.id ℝ ℂ + (b • innerSL ℝ z).smulRight z).toLinearMap =
      a * (a + b * ‖z‖ ^ 2) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm,
    Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.inner]
  ring

/-- The contraction of the plane preserves the orientation. -/
lemma det_fderiv_tubeFactor_pos (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ tubeFactor z).toLinearMap := by
  set s := ‖z‖ ^ 2 + 2 with hs
  have hs0 : 0 < s := by positivity
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 + 2) (2 • innerSL ℝ z) z :=
    ((hasFDerivAt_id z).norm_sq.congr_fderiv (by simp)).add_const 2
  have hd : HasFDerivAt tubeFactor
      ((√s)⁻¹ • ContinuousLinearMap.id ℝ ℂ +
        ((-((√s) ^ 2)⁻¹) • (1 / (2 * √s)) • (2 • innerSL ℝ z)).smulRight z) z :=
    ((hasDerivAt_inv (Real.sqrt_pos.2 hs0).ne').comp_hasFDerivAt z (h1.sqrt hs0.ne')).smul
      (hasFDerivAt_id z)
  have hr : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  rw [hd.fderiv, show (-((√s) ^ 2)⁻¹) • (1 / (2 * √s)) • (2 • innerSL ℝ z) =
    (-((√s) ^ 2)⁻¹ * (1 / (2 * √s)) * 2) • innerSL ℝ z by module, det_smul_id_add_smulRight,
    show ‖z‖ ^ 2 = s - 2 by rw [hs]; ring]
  field_simp
  nlinarith

/-- The tube preserves the orientation of the solid torus. -/
theorem isOrientationPreserving_tube :
    IsOrientationPreserving orientation orientation tube := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_cover y
  let g : ℝ × ℂ → ℝ × ℂ := fun w => (w.1, tubeFactor w.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_tubeFactor.comp contDiff_snd)
  refine PreservesOrientationAt.of_comp_right (f := cover) (x := x) (o := coverManifoldOrientation)
    (preserves_orientation_cover x) ?_ (contMDiff_tube.mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp))
  rw [show tube ∘ cover = cover ∘ g from rfl]
  refine PreservesOrientationAt.comp (o' := coverManifoldOrientation)
    (preserves_orientation_cover _) ?_ (contMDiff_cover.mdifferentiableAt (by simp))
    (hg.contMDiff.mdifferentiableAt (by simp))
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) g x).toLinearMap
    coverOrientation coverOrientation
  have hd : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ tubeFactor x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hasFDerivAt_fst.prodMk
      ((contDiff_tubeFactor.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd)
  rw [differential, hd.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ coverOrientation).2 ?_
  have e : ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ tubeFactor x.2).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap =
        LinearMap.id.prodMap (fderiv ℝ tubeFactor x.2).toLinearMap := by ext v <;> simp
  show 0 < LinearMap.det (ContinuousLinearMap.toLinearMap _)
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact det_fderiv_tubeFactor_pos x.2

/-- The upper half of the thickened torus goes to the tube about the core. -/
lemma shell_comp_raise : shell ∘ Skein.raise (F := Torus) = tube ∘ shell := by
  funext p
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  have hr : (shellRadius p.2) ^ 2 = (1 - p.2) / p.2 := Real.sq_sqrt (div_pos (by linarith) h0).le
  refine Prod.ext rfl ?_
  simp only [Function.comp_apply, shell, tube, Skein.raise, norm_smul, Circle.norm_coe,
    mul_one, Real.norm_of_nonneg (shellRadius_pos p.2.2).le, hr, smul_smul]
  congr 1
  rw [shellRadius, shellRadius, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The lower half of the thickened torus stays outside the tube about the core. -/
lemma disjoint_range_shell_lower :
    Disjoint (range tube) (range (shell ∘ Skein.lower (F := Torus))) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  have h := norm_tube_snd_lt_one x
  rw [← hp, Function.comp_apply, norm_shell_snd] at h
  refine not_lt.2 ?_ h
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  simp only [Skein.lower, shellRadius]
  rw [Real.one_le_sqrt, le_div_iff₀ (by positivity)]
  linarith

end Canon.SolidTorus
