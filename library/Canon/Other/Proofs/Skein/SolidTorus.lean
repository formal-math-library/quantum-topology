import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Parallel copies of the core of a solid torus

In the open solid torus `Circle × ℂ` we give the framed links made of `k` parallel copies of the
core, for each integer framing: the copies are longitudes of the band that leaves the core in the
direction of its framing.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SolidTorus

/-- The ribbon along the `j`-th parallel of the core with framing `n`: its point at time `t` and
displacement `s` is `(u, (j + s) uⁿ)` with `u` at the angle `2πt`. -/
def coreRibbon (n : ℤ) (j : ℕ) (x : ℝ × ℝ) : Circle × ℂ :=
  (Circle.exp (2 * Real.pi * x.1),
    ((j + x.2 : ℝ) : ℂ) * ((Circle.exp (2 * Real.pi * x.1) ^ n : Circle) : ℂ))

theorem coe_exp_zpow (n : ℤ) (t : ℝ) :
    ((Circle.exp (2 * Real.pi * t) ^ n : Circle) : ℂ) =
      Complex.exp ((n * (2 * Real.pi) * Complex.I : ℂ) * t) := by
  rw [← Circle.exp_zsmul, Circle.coe_exp]
  push_cast [zsmul_eq_mul]
  ring_nf

theorem contMDiff_coreRibbon (n : ℤ) (j : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (coreRibbon n j) := by
  refine (contMDiff_circleExp.comp (ContDiff.contMDiff (by fun_prop))).prodMk ?_
  refine ContDiff.contMDiff ?_
  simp only [coe_exp_zpow]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_snd)).mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp

/-- The ribbon followed by the inclusion of the circle in the plane. -/
theorem hasFDerivAt_coreRibbon (n : ℤ) (j : ℕ) (t r : ℝ) :
    HasFDerivAt (fun x ↦ (((coreRibbon n j x).1 : ℂ), (coreRibbon n j x).2))
      (((Complex.exp (2 * Real.pi * Complex.I * t) * (2 * Real.pi * Complex.I)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
        ((Complex.exp ((n * (2 * Real.pi) * Complex.I : ℂ) * t) *
              (((j : ℂ) + r) * (n * (2 * Real.pi) * Complex.I))) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          Complex.exp ((n * (2 * Real.pi) * Complex.I : ℂ) * t) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) (t, r) := by
  have he : ∀ c : ℂ, HasFDerivAt (fun x : ℝ × ℝ ↦ Complex.exp (c * x.1))
      ((Complex.exp (c * t) * c) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (t, r) := fun c ↦ by
    have := ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
      (x := (t, r))).const_mul c
    simpa [smul_smul] using this.cexp
  have hs : HasFDerivAt (fun x : ℝ × ℝ ↦ ((j : ℂ) + (x.2 : ℂ)))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, r) :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt).const_add _
  have h := (he (2 * Real.pi * Complex.I)).prodMk (hs.mul (he (n * (2 * Real.pi) * Complex.I)))
  have hfun : (fun x ↦ (((coreRibbon n j x).1 : ℂ), (coreRibbon n j x).2)) = fun x : ℝ × ℝ ↦
      (Complex.exp (2 * Real.pi * Complex.I * x.1),
        ((j : ℂ) + x.2) * Complex.exp ((n * (2 * Real.pi) * Complex.I : ℂ) * x.1)) := by
    funext x
    simp only [coreRibbon, coe_exp_zpow, Circle.coe_exp]
    push_cast
    ring_nf
  rw [hfun]
  refine h.congr_fderiv ?_
  simp only [smul_smul]
  congr 3
  ring

theorem injective_mfderiv_coreRibbon (n : ℤ) (j : ℕ) (t r : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon n j) (t, r)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y : Circle × ℂ ↦ ((y.1 : ℂ), y.2)) :=
    (hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd
  have h := (hasFDerivAt_coreRibbon n j t r).hasMFDerivAt.mfderiv
  have hc := mfderiv_comp (t, r) (hP.mdifferentiableAt (by simp))
    ((contMDiff_coreRibbon n j).mdifferentiableAt (by simp) (x := (t, r)))
  rw [Function.comp_def, h] at hc
  intro v w hvw
  have hi : ∀ u : ℝ × ℝ, (((Complex.exp (2 * Real.pi * Complex.I * t) *
      (2 * Real.pi * Complex.I)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
        ((Complex.exp ((n * (2 * Real.pi) * Complex.I : ℂ) * t) *
              (((j : ℂ) + r) * (n * (2 * Real.pi) * Complex.I))) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          Complex.exp ((n * (2 * Real.pi) * Complex.I : ℂ) * t) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) u = 0 → u = 0 := by
    intro u hu
    simp [Prod.ext_iff, Complex.exp_ne_zero, Real.pi_ne_zero] at hu
    obtain ⟨h₁, h₂⟩ := hu
    simp [h₁, Complex.exp_ne_zero] at h₂
    exact Prod.ext h₁ h₂
  rw [← sub_eq_zero]
  refine hi _ ?_
  refine (congrArg (fun f ↦ f (v - w)) hc).trans ?_
  set D := mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon n j) (t, r)
  set P := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y : Circle × ℂ ↦ ((y.1 : ℂ), y.2))
    (coreRibbon n j (t, r))
  show P (D (v - w)) = _
  rw [show D (v - w) = 0 from (map_sub D v w).trans (sub_eq_zero.2 hvw)]
  exact map_zero P

/-- The framed parallels: the copy `j` at time `t` is `coreRibbon n j (t, 0)`, framed by the
derivative of the ribbon across itself. -/
def coreBand (n : ℤ) (k : ℕ) (j : Fin k) (t : ℝ) :
    TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon n j) ⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩

theorem isFramedLinkBand_coreBand (n : ℤ) (k : ℕ) : IsFramedLinkBand (coreBand n k) := by
  have hper : ∀ (j : ℕ) (x : ℝ × ℝ), coreRibbon n j (x + (1, 0)) = coreRibbon n j x := by
    intro j x
    simp [coreRibbon, mul_add, Circle.exp_add, Circle.exp_two_pi]
  refine ⟨fun j ↦ ?_, fun j t ↦ ?_, fun i j s t h ↦ ?_, fun j t ↦ ?_⟩
  · refine ((contMDiff_coreRibbon n j).contMDiff_tangentMap (by simp)).comp ?_
    exact (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).comp
      (contDiff_id.prodMk contDiff_const).contMDiff
  · have hshift : coreRibbon n j ∘ (fun x ↦ x + (1, 0)) = coreRibbon n j :=
      funext (hper j)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x ↦ x + ((1, 0) : ℝ × ℝ))
        (t, (0 : ℝ)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      ((hasFDerivAt_id _).add_const _).hasMFDerivAt
    have hc := ((contMDiff_coreRibbon n j).mdifferentiableAt (by simp)
      (x := (t, (0 : ℝ)) + (1, 0))).hasMFDerivAt.comp (t, (0 : ℝ)) hd
    rw [hshift] at hc
    unfold coreBand
    rw [show ((t + 1, (0 : ℝ)) : ℝ × ℝ) = (t, 0) + (1, 0) by simp]
    refine Bundle.TotalSpace.ext (hper j (t, 0)) (heq_of_eq ?_)
    exact (congrArg (fun f ↦ f ((0, 1) : ℝ × ℝ)) hc.mfderiv).symm
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (show coreRibbon n i (s, 0) = coreRibbon n j (t, 0) from h)
    simp only [coreRibbon] at h₁ h₂
    rw [h₁] at h₂
    simp only [add_zero] at h₂
    refine ⟨Fin.ext ?_, ?_⟩
    · exact_mod_cast mul_right_cancel₀ (Circle.coe_ne_zero _) h₂
    · obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (show Circle.exp
          (2 * Real.pi * t - 2 * Real.pi * s) = 1 by rw [Circle.exp_sub, h₁, div_self'])
      refine ⟨m, ?_⟩
      have := Real.pi_pos
      nlinarith
  · set F := mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon n j) (t, 0) with hF
    have hv : curveVelocity ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun u ↦ coreRibbon n j (u, 0)) t =
        F ((1, 0) : ℝ × ℝ) := by
      have hline : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ ↦ (u, (0 : ℝ))) t
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
        ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt
      have hc := ((contMDiff_coreRibbon n j).mdifferentiableAt (by simp)
        (x := (t, (0 : ℝ)))).hasMFDerivAt.comp t hline
      exact congrArg (fun f ↦ f (1 : ℝ)) hc.mfderiv
    show LinearIndependent ℝ (M := TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon n j (t, 0)))
      ![curveVelocity ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun u ↦ coreRibbon n j (u, 0)) t,
        F ((0, 1) : ℝ × ℝ)]
    rw [hv]
    have hli : LinearIndependent ℝ ![((1, 0) : ℝ × ℝ), (0, 1)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      simpa using hab
    have := hli.map' F.toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_mfderiv_coreRibbon n j t 0))
    have e : (![F ((1, 0) : ℝ × ℝ), F ((0, 1) : ℝ × ℝ)] :
        Fin 2 → TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon n j (t, 0))) =
        F.toLinearMap ∘ ![((1, 0) : ℝ × ℝ), (0, 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact this

/-- The `k`-fold cable of the `n`-framed core of the solid torus by parallels: the copy `j < k` runs
through the points `(u, j uⁿ)` as `u` runs once around the circle, and is framed by the
displacement vector `(0, uⁿ)`. For `k = 0` it is the empty link.


-/
def framedParallelCores (n : ℤ) (k : ℕ) : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) where
  numComponents := k
  band := coreBand n k
  isFramedLinkBand := isFramedLinkBand_coreBand _ _

end Canon.SolidTorus

end
