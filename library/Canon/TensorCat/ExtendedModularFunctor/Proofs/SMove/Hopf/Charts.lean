/-
The slabs of the two balls as charts of the three-sphere.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Halves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Shell

/-!
# The slabs of the balls in the sphere

Below the height `33/32` the slab of a ball is the cone `(x, y, r) ↦ (r/8) • d`, `d` the direction
of the point of the plane over `(x, y)`: up to the height `1` by definition, above it because the
shell begins with the cone.  Hence both slabs are charts of the sphere which preserve the
orientation.

## Main results

* `BordismPresentation.ModularFunctor.hopfSpace_eq_cone`.
* `BordismPresentation.ModularFunctor.contMDiffAt_hopfChart`, `preservesAt_hopfChart`,
  `isLocalDiffeomorphAt_hopfChart`, and the same for `hopfCochart`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric RibbonGraphB
open CGP.UnitBall (flipHeight contDiff_flipHeight preservesAt_neg_flipHeight)

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem holePlane_eq (q : ℝ × ℝ) : holePlane q =
    ((wordPlacement 3).profileHomeo.symm (q.2 - 1 / 2) : ℝ) +
      (((1 / 2 - q.1) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [holePlane, Homeomorph.symm_apply_eq, Placement.planeHomeo_apply, faceCoord]
  apply Complex.ext <;> simp [← Placement.profileHomeo_apply, mul_div_cancel₀]

theorem contDiff_profileHomeo_symm {n : ℕ} (π : Placement n) :
    ContDiff ℝ ∞ π.profileHomeo.symm :=
  π.profileHomeo.contDiff_symm_deriv (fun x => (π.deriv_profile_pos x).ne')
    (fun x => (π.contDiff_profile.differentiable (by simp) x).hasDerivAt) π.contDiff_profile

theorem contDiff_holePlane : ContDiff ℝ ∞ holePlane := by
  rw [funext holePlane_eq]
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_profileHomeo_symm _).comp
    (contDiff_snd.sub contDiff_const))).add ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub contDiff_fst).div_const _)).mul contDiff_const)

theorem hasFDerivAt_holePlane (q : ℝ × ℝ) : ∃ a : ℝ, 0 < a ∧ HasFDerivAt holePlane
    ((a • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ) -
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I) q := by
  set π := wordPlacement 3
  set x := π.profileHomeo.symm (q.2 - 1 / 2)
  have hd : HasDerivAt π.profileHomeo.symm (deriv π.profile x)⁻¹ (q.2 - 1 / 2) :=
    (π.contDiff_profile.differentiable (by simp) x).hasDerivAt.of_local_left_inverse
      π.profileHomeo.symm.continuous.continuousAt (π.deriv_profile_pos x).ne'
      (Eventually.of_forall fun y => π.profileHomeo.apply_symm_apply y)
  refine ⟨(deriv π.profile x)⁻¹, inv_pos.2 (π.deriv_profile_pos x), ?_⟩
  have h1 := (hd.comp_hasFDerivAt q
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ))).smul_const (1 : ℂ)
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_sub (1 / 2 : ℝ)).smul_const
    (Complex.I / 2)
  refine ((h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun p => ?_)
  · simp [Complex.ext_iff]
    ring
  · simp [holePlane_eq, Complex.ext_iff, π]
    ring

/-- The cone on the directions over a point of the face at the height `r`, of radius `r / 8`. -/
def holeCone (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2 / 8) • holeDir (holePlane (p.1, p.2.1))

theorem contDiff_holeCone : ContDiff ℝ ∞ holeCone :=
  (contDiff_snd.snd.div_const _).smul
    (contDiff_holeDir.comp (contDiff_holePlane.comp (contDiff_fst.prodMk contDiff_snd.fst)))

theorem det3_fderiv_holeCone_pos {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    0 < det3 (fderiv ℝ holeCone p (1, 0, 0)) (fderiv ℝ holeCone p (0, 1, 0))
      (fderiv ℝ holeCone p (0, 0, 1)) := by
  obtain ⟨a, ha, hA⟩ := hasFDerivAt_holePlane (p.1, p.2.1)
  set z := holePlane (p.1, p.2.1) with hz
  have hD := (contDiff_holeDir.differentiable (by simp) z).hasFDerivAt
  have hq : HasFDerivAt (fun v : ℝ × ℝ × ℝ => (v.1, v.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  have hr : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2 / 8) ((8 : ℝ)⁻¹ •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
    simpa [div_eq_inv_mul] using
      (hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))).const_mul (8 : ℝ)⁻¹
  have hh : HasFDerivAt (fun v : ℝ × ℝ × ℝ => holeDir (holePlane (v.1, v.2.1))) _ p :=
    HasFDerivAt.comp (g := holeDir) (f := fun v : ℝ × ℝ × ℝ => holePlane (v.1, v.2.1)) p hD
      (HasFDerivAt.comp (g := holePlane) (f := fun v : ℝ × ℝ × ℝ => (v.1, v.2.1)) p hA hq)
  have h : HasFDerivAt holeCone _ p := hr.smul hh
  have hpos : 0 < a * p.2.2 ^ 2 / 1024 *
      det3 (holeDir z) (fderiv ℝ holeDir z 1) (fderiv ℝ holeDir z Complex.I) :=
    mul_pos (by positivity) (det3_holeDir_pos z)
  refine hpos.trans_eq ?_
  rw [h.fderiv]
  simp [det3, ← hz, Prod.smul_fst, Prod.smul_snd]
  rw [show (a : ℂ) = a • (1 : ℂ) by simp,
    show (2⁻¹ : ℂ) * Complex.I = (2⁻¹ : ℝ) • Complex.I by simp [Complex.real_smul], map_smul,
    map_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

variable {Θ : ℝ → ℂ → ℂ}

/-- **The slab is a cone below the height `33/32`**: the shell begins with the cone. -/
theorem hopfSpace_eq_cone (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ≤ 33 / 32) : hopfSpace Θ p = holeCone p := by
  rw [hopfSpace]
  split_ifs with h1
  · rfl
  have ht : p.2.2 - 1 ≤ 1 / 32 := by linarith
  rw [hopfShell_eq, smoothStep_of_le (by norm_num) ht, hopfDir_zero hΘ, shellRadius,
    smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 3 / 16) (by linarith), sub_zero, one_mul,
    zero_mul, add_zero, OnePoint.elim_some, show (1 + (p.2.2 - 1)) / 8 = p.2.2 / 8 by ring]
  have h1 := (dirGauge_mem (sqRadius_holeDir (holePlane (p.1, p.2.1)))).2
  have hg := dirGauge_smul (show 0 ≤ p.2.2 / 8 by linarith) (holeDir (holePlane (p.1, p.2.1)))
  exact pressMap_of_inner ((le_max_left _ _).trans (hg.trans_le (by nlinarith)))
    ((le_max_right _ _).trans (hg.trans_le (by nlinarith)))

theorem eventuallyEq_hopfChart (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 < 33 / 32) : hopfChart Θ =ᶠ[𝓝 p] solidPoint ∘ holeCone := by
  filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds hp] with q hq
  exact congrArg solidPoint (hopfSpace_eq_cone hΘ (le_of_lt hq))

theorem contMDiffAt_hopfChart (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 < 33 / 32) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart Θ) p :=
  ((contMDiff_solidPoint _).comp p contDiff_holeCone.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (eventuallyEq_hopfChart hΘ hp)

/-- **The slab of the first ball preserves the orientation.** -/
theorem preservesAt_hopfChart (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Ioo (0 : ℝ) (33 / 32)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) (hopfChart Θ) p :=
  ((preservesAt_solidPoint _).comp (preservesAt_space_of_det3_pos (det3_fderiv_holeCone_pos hp.1))
    (contMDiff_solidPoint.mdifferentiable (by simp) _)
    (contDiff_holeCone.differentiable (by simp) p).mdifferentiableAt).congr_of_eventuallyEq
      (eventuallyEq_hopfChart hΘ hp.2).symm

/-- The slab of the first ball is a chart. -/
theorem isLocalDiffeomorphAt_hopfChart (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (0 : ℝ) (33 / 32)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart Θ) p := by
  obtain ⟨A, hA, -⟩ := preservesAt_hopfChart hΘ hp
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.mem_of_superset ((isOpen_lt continuous_snd.snd continuous_const).mem_nhds
      (show p ∈ {q : ℝ × ℝ × ℝ | q.2.2 < 33 / 32} from hp.2))
      fun q hq => contMDiffAt_hopfChart hΘ hq)
    ((funext hA : ⇑A = _) ▸ A.bijective)

theorem contMDiffAt_hopfCochart (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : -(1 / 32) < p.2.2) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfCochart Θ) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (((Manifold.contMDiff_sphereEquiv (n := 3) swapTori).of_le le_top) _).comp p
    ((contMDiffAt_hopfChart hΘ (p := flipHeight p) (by simp [flipHeight]; linarith)).comp p
      contDiff_flipHeight.contMDiff.contMDiffAt)

/-- **The slab of the second ball preserves the orientation**: both reflections reverse it. -/
theorem preservesAt_hopfCochart (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Ioo (-(1 / 32) : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) (hopfCochart Θ) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : (flipHeight p).2.2 ∈ Ioo (0 : ℝ) (33 / 32) := by
    simp only [flipHeight, mem_Ioo]
    constructor <;> linarith [hp.1, hp.2]
  have hd := (contMDiffAt_hopfChart hΘ hc.2).mdifferentiableAt (by simp)
  have hf := (contDiff_flipHeight.differentiable (by simp) p).mdifferentiableAt
  have hs := (Manifold.reverses_sphereEquiv_iff 3 swapTori).2 det_swapTori
  have h := ((hs (hopfChart Θ (flipHeight p))).comp (preservesAt_hopfChart hΘ hc)
    ((Manifold.contMDiff_sphereEquiv (n := 3) swapTori).mdifferentiable (by simp) _) hd).neg_neg
  rw [Manifold.Orientation.neg_neg] at h
  exact h.comp (preservesAt_neg_flipHeight p)
    (((Manifold.contMDiff_sphereEquiv (n := 3) swapTori).mdifferentiable (by simp) _).comp _ hd) hf

/-- The slab of the second ball is a chart. -/
theorem isLocalDiffeomorphAt_hopfCochart (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (-(1 / 32) : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfCochart Θ) p := by
  obtain ⟨A, hA, -⟩ := preservesAt_hopfCochart hΘ hp
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd.snd).mem_nhds
      (show p ∈ {q : ℝ × ℝ × ℝ | -(1 / 32) < q.2.2} from hp.1))
      fun q hq => contMDiffAt_hopfCochart hΘ hq)
    ((funext hA : ⇑A = _) ▸ A.bijective)

end BordismPresentation.ModularFunctor

end
