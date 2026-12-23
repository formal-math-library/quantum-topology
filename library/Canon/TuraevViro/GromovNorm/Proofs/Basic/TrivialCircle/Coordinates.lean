/-
A smooth tube round a horizontal circle of space, and a smooth tube holding a given bounded set.
-/
import Canon.Bridge.Proofs.TuraevViro.SmoothTubes
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTube

/-!
# Standard tubes in space

The tube round the circle of radius `2` about the vertical axis whose open unit tube is the open
solid torus of revolution of radius `1`, with a vertical longitude, and the tubes of space, one of
which holds any given bounded set.

## Main results

* `Canon.exists_circleTube`
* `Canon.exists_wideTube`
-/

noncomputable section

open Set Function Topology Filter Module
open Canon.Skein (vertical)
open scoped Manifold ContDiff Real

namespace Canon

/-- A translation of space followed by a dilation. -/
private theorem isLocalDiffeomorph_affine {L : ℝ} (hL : L ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => L • (x - v) := by
  refine isLocalDiffeomorph_of_bijective_mfderiv
    ((contDiff_id.sub contDiff_const).const_smul L).contMDiff fun x => ?_
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => L • (x - v))
      (L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    ((hasFDerivAt_id x).sub_const v).fun_const_smul L
  rw [hd.hasMFDerivAt.mfderiv]
  exact MulAction.bijective (Units.mk0 L hL)

/-- The turned solid torus is a local diffeomorphism. -/
theorem RoundTube.isLocalDiffeomorph_spin :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ RoundTube.spin := by
  refine isLocalDiffeomorph_of_bijective_mfderiv RoundTube.contMDiff_spin fun x => ?_
  have hi := RoundTube.isOrientationPreserving_spin.injective_mfderiv x
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hi⟩

/-- The squeezed disc in the transverse coordinates of the turned solid torus. -/
private def circleTubeCoord (z : ℂ) : ℂ :=
  ⟨8 / 3 * (shrinkPlane z).re, 4 * Real.log (2 / 3 * (2 + (shrinkPlane z).im))⟩

private theorem two_add_im_pos (z : ℂ) : 0 < 2 + (shrinkPlane z).im := by
  have := (abs_le.1 (Complex.abs_im_le_norm (shrinkPlane z))).1
  linarith [norm_shrinkPlane_lt_two z]

private theorem isLocalDiffeomorph_circleTubeCoord :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ circleTubeCoord := by
  intro z
  have hS : IsOpen {w : ℂ | 0 < 2 + w.im} := isOpen_lt continuous_const (by fun_prop)
  let Ψ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toFun := fun w => ⟨8 / 3 * w.re, 4 * Real.log (2 / 3 * (2 + w.im))⟩
      invFun := fun v => ⟨3 / 8 * v.re, 3 / 2 * Real.exp (v.im / 4) - 2⟩
      source := {w | 0 < 2 + w.im}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun v _ => show 0 < 2 + (3 / 2 * Real.exp (v.im / 4) - 2) by
        linarith [Real.exp_pos (v.im / 4)]
      left_inv' := fun w hw => by
        apply Complex.ext
        · show 3 / 8 * (8 / 3 * w.re) = w.re
          ring
        · show 3 / 2 * Real.exp (4 * Real.log (2 / 3 * (2 + w.im)) / 4) - 2 = w.im
          rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
            Real.exp_log (mul_pos (by norm_num) hw)]
          ring
      right_inv' := fun v _ => by
        apply Complex.ext
        · show 8 / 3 * (3 / 8 * v.re) = v.re
          ring
        · show 4 * Real.log (2 / 3 * (2 + (3 / 2 * Real.exp (v.im / 4) - 2))) = v.im
          rw [show 2 / 3 * (2 + (3 / 2 * Real.exp (v.im / 4) - 2)) = Real.exp (v.im / 4) by ring,
            Real.log_exp]
          ring
      open_source := hS
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 (Complex.equivRealProdCLM.symm.contDiff
        |>.comp_contDiffOn (s := {w : ℂ | 0 < 2 + w.im})
          (f := fun w : ℂ => (8 / 3 * w.re, 4 * Real.log (2 / 3 * (2 + w.im))))
          ((contDiff_const.mul Complex.reCLM.contDiff).contDiffOn.prodMk
            (contDiffOn_const.mul ((contDiff_const.mul
              (contDiff_const.add Complex.imCLM.contDiff)).contDiffOn.log
                fun w hw => (mul_pos (by norm_num) (show 0 < 2 + w.im from hw)).ne'))))
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 (Complex.equivRealProdCLM.symm.contDiff
        |>.comp (f := fun v : ℂ => (3 / 8 * v.re, 3 / 2 * Real.exp (v.im / 4) - 2))
          ((contDiff_const.mul Complex.reCLM.contDiff).prodMk
            ((contDiff_const.mul (Complex.imCLM.contDiff.div_const 4).exp).sub
              contDiff_const))).contDiffOn }
  exact (isLocalDiffeomorph_shrinkPlane z).comp _ _ ⟨Ψ, two_add_im_pos z, fun _ _ => rfl⟩

/-- **The tube of the round circle.**  An open smooth tube in a cube of half width `6` whose open
unit tube is the solid torus of revolution of radii `2` and `1` and whose straight core is the
circle of radius `2` framed upwards. -/
theorem exists_circleTube :
    ∃ σ : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding σ ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ ∧
      σ '' {p | ‖p.2‖ < 1} = {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1} ∧
      (∀ p i, |σ p i| < 6) ∧
      ∀ t, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        (⟨!₂[2 * Real.cos (2 * π * t), 2 * Real.sin (2 * π * t), 0], (2 / √3) • vertical⟩ :
          TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  set σ : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[(2 + (shrinkPlane p.2).im) * (p.1 : ℂ).re, (2 + (shrinkPlane p.2).im) * (p.1 : ℂ).im,
      (shrinkPlane p.2).re] with hσdef
  have hspin : σ = fun p =>
      (1 : ℝ) • (RoundTube.spin (p.1, circleTubeCoord p.2) - !₂[3, 0, 1 / 2]) := by
    funext p
    have he : 3 / 2 * Real.exp ((circleTubeCoord p.2).im / 4) = 2 + (shrinkPlane p.2).im := by
      show 3 / 2 * Real.exp (4 * Real.log (2 / 3 * (2 + (shrinkPlane p.2).im)) / 4) = _
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
        Real.exp_log (mul_pos (by norm_num) (two_add_im_pos p.2))]
      ring
    have hre : (circleTubeCoord p.2).re = 8 / 3 * (shrinkPlane p.2).re := rfl
    rw [one_smul]
    ext i
    fin_cases i <;> simp [hσdef, RoundTube.spin, he, hre]
    all_goals ring
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ := by
    rw [hspin]
    intro p
    exact ((((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorph_circleTubeCoord p.2)).comp _ _
        (RoundTube.isLocalDiffeomorph_spin _)).comp _ _
        (isLocalDiffeomorph_affine one_ne_zero _ _)
  have hdisc : Injective circleTubeCoord := fun a b h => by
    refine injective_shrinkPlane (Complex.ext ?_ ?_)
    · have := congrArg Complex.re h
      simpa [circleTubeCoord] using this
    · have := congrArg Complex.im h
      simp only [circleTubeCoord] at this
      have h' := Real.log_injOn_pos (mul_pos (by norm_num) (two_add_im_pos a))
        (mul_pos (by norm_num) (two_add_im_pos b)) (mul_left_cancel₀ (by norm_num) this)
      linarith
  have hinj : Injective σ := by
    rw [hspin]
    exact (smul_right_injective _ one_ne_zero).comp ((sub_left_injective).comp
      (RoundTube.spin_injective.comp (injective_id.prodMap hdisc)))
  have hu : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have hsq : ∀ p, √(σ p 0 ^ 2 + σ p 1 ^ 2) = 2 + (shrinkPlane p.2).im ∧
      σ p 2 = (shrinkPlane p.2).re := fun p => by
    refine ⟨?_, by simp [hσdef]⟩
    rw [show σ p 0 ^ 2 + σ p 1 ^ 2 = (2 + (shrinkPlane p.2).im) ^ 2 by
      simp only [hσdef, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (2 + (shrinkPlane p.2).im) ^ 2 * hu p.1,
      Real.sqrt_sq (two_add_im_pos p.2).le]
  have hn : ∀ w : ℂ, ‖w‖ < 1 ↔ w.im ^ 2 + w.re ^ 2 < 1 := fun w => by
    rw [← sq_lt_one_iff₀ (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> linarith
  refine ⟨σ, .of_continuous_injective_isOpenMap hl.contMDiff.continuous hinj hl.isOpenMap, hl,
    Subset.antisymm ?_ ?_, fun p i => ?_, fun t => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    show (√(σ p 0 ^ 2 + σ p 1 ^ 2) - 2) ^ 2 + σ p 2 ^ 2 < 1
    rw [(hsq p).1, (hsq p).2, add_sub_cancel_left, ← hn]
    exact (norm_shrinkPlane_lt_one_iff _).2 hp
  · intro x hx
    set ρ := √(x 0 ^ 2 + x 1 ^ 2) with hρ
    have hx' : (ρ - 2) ^ 2 + x 2 ^ 2 < 1 := hx
    have hρ0 : 0 < ρ := by nlinarith [Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
    have hρ2 : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨z, hz⟩ := exists_shrinkPlane_eq (v := (⟨x 2, ρ - 2⟩ : ℂ)) ((hn _).2 hx')
    have hc : (⟨x 0 / ρ, x 1 / ρ⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, ← SetLike.mem_coe]
      show _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      field_simp
      linarith
    refine ⟨(⟨_, hc⟩, z), show ‖z‖ < 1 from (norm_shrinkPlane_lt_one_iff z).1 ?_, ?_⟩
    · rw [hz]
      exact (hn _).2 hx'
    · ext i
      fin_cases i <;> simp [hσdef, hz] <;> field_simp
  · have h2 := norm_shrinkPlane_lt_two p.2
    have hr := Complex.abs_re_le_norm (shrinkPlane p.2)
    have hi := abs_le.1 (Complex.abs_im_le_norm (shrinkPlane p.2))
    have h1 := (Complex.abs_re_le_norm (p.1 : ℂ)).trans (Circle.norm_coe _).le
    have h1' := (Complex.abs_im_le_norm (p.1 : ℂ)).trans (Circle.norm_coe _).le
    fin_cases i
    · show |(2 + (shrinkPlane p.2).im) * (p.1 : ℂ).re| < 6
      rw [abs_mul, abs_of_pos (two_add_im_pos p.2)]
      nlinarith [abs_nonneg (p.1 : ℂ).re, two_add_im_pos p.2]
    · show |(2 + (shrinkPlane p.2).im) * (p.1 : ℂ).im| < 6
      rw [abs_mul, abs_of_pos (two_add_im_pos p.2)]
      nlinarith [abs_nonneg (p.1 : ℂ).im, two_add_im_pos p.2]
    · show |(shrinkPlane p.2).re| < 6
      linarith
  · have hd : HasFDerivAt shrinkPlane ((2 / √3) • ContinuousLinearMap.id ℝ ℂ) 0 :=
      hasFDerivAt_shrinkPlane_zero
    set g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := σ ∘ Link.tubeCover
    have hg : ∀ q : ℝ × ℂ, g q = !₂[(2 + (shrinkPlane q.2).im) * Real.cos (2 * π * q.1),
        (2 + (shrinkPlane q.2).im) * Real.sin (2 * π * q.1), (shrinkPlane q.2).re] := fun q => by
      have hc : (Circle.exp (2 * π * q.1) : ℂ).re = Real.cos (2 * π * q.1) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have hs : (Circle.exp (2 * π * q.1) : ℂ).im = Real.sin (2 * π * q.1) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      simp only [g, hσdef, Function.comp_apply, Link.tubeCover, hc, hs]
    have hgs : DifferentiableAt ℝ g (t, 0) := by
      rw [funext hg]
      refine differentiableAt_euclidean.2 fun i => ?_
      have hs : DifferentiableAt ℝ (fun q : ℝ × ℂ => shrinkPlane q.2) (t, 0) :=
        DifferentiableAt.comp (g := shrinkPlane) (f := Prod.snd) (t, 0) hd.differentiableAt
          differentiableAt_snd
      have hre : DifferentiableAt ℝ (fun q : ℝ × ℂ => (shrinkPlane q.2).re) (t, 0) :=
        Complex.reCLM.differentiableAt.comp (t, 0) hs
      have him : DifferentiableAt ℝ (fun q : ℝ × ℂ => (shrinkPlane q.2).im) (t, 0) :=
        Complex.imCLM.differentiableAt.comp (t, 0) hs
      fin_cases i <;> simp <;> fun_prop
    have h0 : shrinkPlane 0 = 0 := by simp [shrinkPlane]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show g (t, 0) = _
      simp [hg, h0]
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g (t, 0) ((0 : ℝ), (1 : ℂ)) = _
    rw [mfderiv_eq_fderiv]
    have hline : HasDerivAt (fun s : ℝ => ((t : ℝ), (s : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).ofReal_comp)
    refine (hgs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
    have hz : HasDerivAt (fun s : ℝ => shrinkPlane (s : ℂ)) ((2 / √3) • (1 : ℂ)) 0 := by
      exact (hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).ofReal_comp)
        (by simp)).congr_deriv (by simp)
    rw [show (g ∘ fun s : ℝ => ((t : ℝ), (s : ℂ))) = fun s : ℝ =>
        !₂[(2 + (shrinkPlane (s : ℂ)).im) * Real.cos (2 * π * t),
          (2 + (shrinkPlane (s : ℂ)).im) * Real.sin (2 * π * t), (shrinkPlane (s : ℂ)).re] from
      funext fun s => hg _]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz
    refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
      (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
    suffices h : HasDerivAt (fun s : ℝ => (!₂[(2 + (shrinkPlane (s : ℂ)).im) * Real.cos (2 * π * t),
          (2 + (shrinkPlane (s : ℂ)).im) * Real.sin (2 * π * t), (shrinkPlane (s : ℂ)).re] :
            EuclideanSpace ℝ (Fin 3)) i)
        (((2 / √3) • vertical : EuclideanSpace ℝ (Fin 3)) i) 0 from
      h.hasFDerivAt.congr_fderiv (by ext; simp)
    fin_cases i
    · refine (((him.const_add 2).mul_const (Real.cos (2 * π * t))).congr_deriv ?_
        ).congr_of_eventuallyEq (.of_forall fun s => ?_) <;> simp [vertical]
    · refine (((him.const_add 2).mul_const (Real.sin (2 * π * t))).congr_deriv ?_
        ).congr_of_eventuallyEq (.of_forall fun s => ?_) <;> simp [vertical]
    · refine (hre.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_) <;> simp [vertical]

/-- **A wide tube.**  For every bounded set of space there is a smooth open tube of space whose
squeezed part holds the set. -/
theorem exists_wideTube {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Bornology.IsBounded K) :
    ∃ V : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding V ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ V ∧ K ⊆ V '' range shrinkTorus := by
  set v := RoundTube.spin (shrinkTorus (1, 0)) with hv
  have hsh : IsOpen (RoundTube.spin '' range shrinkTorus) :=
    RoundTube.isLocalDiffeomorph_spin.isOpenMap _
      isLocalDiffeomorph_shrinkTorus.isOpenMap.isOpen_range
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hsh v ⟨_, ⟨(1, 0), rfl⟩, rfl⟩
  obtain ⟨R, hR, hKR⟩ := hK.subset_closedBall_lt 0 0
  set L := 2 * R / δ with hLdef
  have hL : 0 < L := by positivity
  set V : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => L • (RoundTube.spin p - v)
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ V := fun p =>
    (RoundTube.isLocalDiffeomorph_spin p).comp _ _ (isLocalDiffeomorph_affine hL.ne' v _)
  have hinj : Injective V :=
    (smul_right_injective _ hL.ne').comp (sub_left_injective.comp RoundTube.spin_injective)
  refine ⟨V, .of_continuous_injective_isOpenMap hl.contMDiff.continuous hinj hl.isOpenMap, hl,
    fun x hx => ?_⟩
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hKR hx)
  obtain ⟨p, hp, hpx⟩ := hball (show v + L⁻¹ • x ∈ Metric.ball v δ by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ hL, hLdef, div_mul_cancel₀ _ hδ.ne']
    linarith)
  refine ⟨p, hp, ?_⟩
  show L • (RoundTube.spin p - v) = x
  rw [hpx, add_sub_cancel_left, smul_inv_smul₀ hL.ne']

end Canon

end
