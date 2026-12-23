/-
Smoothly embedded planes in the sphere and in the torus.
-/
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Basic.Witnesses.ProjectivePlane
import Canon.TopManifold.Witnesses.ClosedSurface
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Discs in the sphere and in the torus

The inverse of stereographic projection from the south pole carries the closed unit disc onto the
upper hemisphere, and the exponential of a plane shrunk to the disc of radius two carries it onto
a disc in the torus.

## Main definitions

* `Sutured.Test.spherePlane`: the plane in the sphere.
* `Sutured.Test.torusPlane`: the plane in the torus.
-/

namespace Sutured.Test

open scoped Manifold ContDiff
open Set Topology Metric Manifold

noncomputable section

/-- The unit sphere of three-space. -/
abbrev UnitSphere2 : Type :=
  ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

attribute [local instance] finrank_real_complex_fact'

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The inverse of stereographic projection from the south pole, in space. -/
def spherePlaneVec (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + ‖z‖ ^ 2)⁻¹ • !₂[2 * z.re, 2 * z.im, 1 - ‖z‖ ^ 2]

theorem norm_spherePlaneVec (z : ℂ) : ‖spherePlaneVec z‖ = 1 := by
  have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [spherePlaneVec, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_eq_one₀ h.ne',
    EuclideanSpace.norm_eq, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) h.le,
    Fin.sum_univ_three]
  simp [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
  ring

theorem contDiff_spherePlaneVec : ContDiff ℝ ∞ spherePlaneVec := by
  have h : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  refine ((contDiff_const.add h).inv fun z => by positivity).smul (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff
  · exact contDiff_const.sub h

/-- The upper coordinates of a point of space, stereographically. -/
def spherePlaneInv (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨v 0 / (1 + v 2), v 1 / (1 + v 2)⟩

theorem one_add_spherePlaneVec_two (z : ℂ) : 1 + spherePlaneVec z 2 = 2 / (1 + ‖z‖ ^ 2) := by
  have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  simp [spherePlaneVec]
  field_simp
  ring

theorem spherePlaneInv_spherePlaneVec (z : ℂ) : spherePlaneInv (spherePlaneVec z) = z := by
  have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [spherePlaneInv, one_add_spherePlaneVec_two]
  apply Complex.ext <;> simp [spherePlaneVec] <;> field_simp

theorem spherePlaneVec_spherePlaneInv {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    (h : -1 < v 2) : spherePlaneVec (spherePlaneInv v) = v := by
  have hs := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) v
  simp [hv, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hs
  have h0 : (0 : ℝ) < 1 + v 2 := by linarith
  have hn : ‖spherePlaneInv v‖ ^ 2 = (1 - v 2) / (1 + v 2) := by
    simp [spherePlaneInv, Complex.sq_norm, Complex.normSq_apply]
    field_simp
    nlinarith
  have hd : 1 + ‖spherePlaneInv v‖ ^ 2 = 2 / (1 + v 2) := by rw [hn]; field_simp; ring
  ext i
  fin_cases i
  · simp [spherePlaneVec, hd]; simp [spherePlaneInv]; field_simp
  · simp [spherePlaneVec, hd]; simp [spherePlaneInv]; field_simp
  · simp [spherePlaneVec, hd, hn]; field_simp; ring

theorem contDiffAt_spherePlaneInv {v : EuclideanSpace ℝ (Fin 3)} (h : 1 + v 2 ≠ 0) :
    ContDiffAt ℝ ∞ spherePlaneInv v := by
  have h2 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => 1 + w 2) v := by fun_prop
  have h0 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w 0) v := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w 1) v := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v
    ((h0.div h2 h).prodMk (h1.div h2 h))

/-- The plane in the unit sphere. -/
def spherePlaneS (z : ℂ) : UnitSphere2 :=
  ⟨spherePlaneVec z, mem_sphere_zero_iff_norm.2 (norm_spherePlaneVec z)⟩

theorem range_spherePlaneS : range spherePlaneS = {p : UnitSphere2 | -1 < p.1 2} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    show -1 < spherePlaneVec z 2
    have := one_add_spherePlaneVec_two z
    have h : (0 : ℝ) < 2 / (1 + ‖z‖ ^ 2) := by positivity
    linarith
  · exact fun h => ⟨spherePlaneInv p.1,
      Subtype.ext (spherePlaneVec_spherePlaneInv (norm_eq_of_mem_sphere p) h)⟩

theorem isOpenEmbedding_spherePlaneS : IsOpenEmbedding spherePlaneS := by
  have hc : Continuous spherePlaneS := contDiff_spherePlaneVec.continuous.subtype_mk _
  have ho : IsOpen {p : UnitSphere2 | -1 < p.1 2} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
  refine ⟨?_, range_spherePlaneS ▸ ho⟩
  have hL : ContinuousOn (fun p : UnitSphere2 => spherePlaneInv p.1) (range spherePlaneS) := by
    rw [range_spherePlaneS]
    intro p hp
    exact ((contDiffAt_spherePlaneInv (v := p.1)
      (ne_of_gt (by linarith [show -1 < p.1 2 from hp]))).continuousAt.comp
        continuous_subtype_val.continuousAt).continuousWithinAt
  refine IsEmbedding.of_comp (g := fun p : range spherePlaneS => spherePlaneInv p.1.1)
    (f := rangeFactorization spherePlaneS) (hc.subtype_mk _) hL.domRestrict ?_ |>
    IsEmbedding.subtypeVal.comp
  convert (IsEmbedding.id : IsEmbedding (id : ℂ → ℂ)) using 1
  funext z
  exact spherePlaneInv_spherePlaneVec z

theorem contMDiff_spherePlaneS : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ spherePlaneS :=
  contDiff_spherePlaneVec.contMDiff.codRestrict_sphere _

/-- The plane in the sphere charted over the half-plane. -/
def spherePlane (z : ℂ) : OverHalfSpace 2 UnitSphere2 :=
  OverHalfSpace.diffeomorph 2 UnitSphere2 ∞ (spherePlaneS z)

theorem isOpenEmbedding_spherePlane : IsOpenEmbedding spherePlane :=
  (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).toHomeomorph.isOpenEmbedding.comp
    isOpenEmbedding_spherePlaneS

theorem contMDiff_spherePlane : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ spherePlane :=
  (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).contMDiff.comp contMDiff_spherePlaneS

theorem injective_mfderiv_spherePlane (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) spherePlane z) := by
  set Ψ := fun y : OverHalfSpace 2 UnitSphere2 =>
    ((OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).symm y : EuclideanSpace ℝ (Fin 3)) with hΨ
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) spherePlane z :=
    contMDiff_spherePlane.mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Ψ (spherePlane z) :=
    (contMDiff_coe_sphere.comp
      (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).symm.contMDiff).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) spherePlaneInv
      (Ψ (spherePlane z)) := by
    refine ((contDiffAt_spherePlaneInv (v := Ψ (spherePlane z)) ?_).differentiableAt
      (by simp)).mdifferentiableAt
    simp only [hΨ, spherePlane, Diffeomorph.symm_apply_apply, spherePlaneS]
    rw [one_add_spherePlaneVec_two]
    positivity
  have he : ((spherePlaneInv ∘ Ψ) ∘ spherePlane) = id := funext fun w => by
    simp [hΨ, spherePlane, spherePlaneS, spherePlaneInv_spherePlaneVec]
  have h := mfderiv_comp z (hi.comp _ hv) hd
  rw [he, mfderiv_id] at h
  intro a b hab
  exact (DFunLike.congr_fun h a).trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (spherePlaneInv ∘ Ψ)
    (spherePlane z)) hab).trans (DFunLike.congr_fun h b).symm)

theorem isOfType_sphereOverHalfSpace : Surface.IsOfType (OverHalfSpace 2 UnitSphere2) 0 0 0 :=
  TopManifold.isOfType_sphere.of_homeomorph
    (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).toHomeomorph

theorem isPlanarAt_sphereOverHalfSpace (y : OverHalfSpace 2 UnitSphere2) : Surface.IsPlanarAt y
    := by
  have h := (Surface.isPlanarAt_homeomorph_iff (OverHalfSpace.diffeomorph 2 UnitSphere2
      ∞).toHomeomorph
    (x := (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).symm y)).2 (Surface.isPlanarAt_sphere _)
  simpa using h

/-! ### The torus -/

/-- The plane shrunk to the disc of radius two. -/
def shrink (z : ℂ) : ℂ := (2 : ℝ) • OpenPartialHomeomorph.univUnitBall z

theorem norm_shrink_lt (z : ℂ) : ‖shrink z‖ < 2 := by
  have h : ‖OpenPartialHomeomorph.univUnitBall z‖ < 1 := by
    have := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (mem_univ z)
    simpa [OpenPartialHomeomorph.univUnitBall] using this
  rw [shrink, norm_smul, Real.norm_two]
  linarith

/-- The inverse of the shrinking. -/
def stretch (w : ℂ) : ℂ := OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • w)

theorem stretch_shrink (z : ℂ) : stretch (shrink z) = z := by
  rw [stretch, shrink, inv_smul_smul₀ two_ne_zero]
  exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ z)

theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  OpenPartialHomeomorph.contDiff_univUnitBall.const_smul (2 : ℝ)

theorem injective_fderiv_shrink (z : ℂ) : Function.Injective (fderiv ℝ shrink z) := by
  have hb : ((2 : ℝ)⁻¹ • shrink z) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_two]
    linarith [norm_shrink_lt z]
  have hs : DifferentiableAt ℝ stretch (shrink z) :=
    (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds hb)).differentiableAt (by simp)).comp _
        (differentiableAt_id.const_smul ((2 : ℝ)⁻¹))
  have h := fderiv_comp z hs (contDiff_shrink.differentiable (by simp) z)
  rw [show stretch ∘ shrink = id from funext stretch_shrink, fderiv_id] at h
  exact fun a b hab => (DFunLike.congr_fun h a).trans
    ((congrArg (fderiv ℝ stretch (shrink z)) hab).trans (DFunLike.congr_fun h b).symm)

/-- The plane in the torus. -/
def torusPlane (z : ℂ) : TorusOverHalfSpace :=
  TorusOverHalfSpace.ofProd (Circle.exp (shrink z).re, Circle.exp (shrink z).im)

theorem contMDiff_torusPlane : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ torusPlane :=
  TorusOverHalfSpace.ofProd.contMDiff.comp
    ((contMDiff_circleExp.comp (Complex.reCLM.contDiff.comp contDiff_shrink).contMDiff).prodMk
      (contMDiff_circleExp.comp (Complex.imCLM.contDiff.comp contDiff_shrink).contMDiff))

theorem exp_injOn_abs_lt {a b : ℝ} (ha : |a| < 2) (hb : |b| < 2)
    (h : Circle.exp a = Circle.exp b) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hp := Real.pi_gt_three
  rcases lt_trichotomy m 0 with hm' | rfl | hm'
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
    nlinarith
  · simpa using hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith

theorem isOpenEmbedding_torusPlane : IsOpenEmbedding torusPlane := by
  have hprod : IsOpenMap fun w : ℂ => (Circle.exp w.re, Circle.exp w.im) :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have hshrink : IsOpenEmbedding shrink :=
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding.comp
      ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).isOpenEmbedding rfl)
  refine TorusOverHalfSpace.ofProd.toHomeomorph.isOpenEmbedding.comp
    (g := TorusOverHalfSpace.ofProd)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun z z' h => ?_)
      (hprod.comp hshrink.isOpenMap))
  · exact ((Circle.exp.continuous.comp Complex.continuous_re).prodMk
      (Circle.exp.continuous.comp Complex.continuous_im)).comp hshrink.continuous
  · simp only [Function.comp_apply, Prod.mk.injEq] at h
    exact hshrink.injective (Complex.ext
      (exp_injOn_abs_lt ((Complex.abs_re_le_norm _).trans_lt (norm_shrink_lt z))
        ((Complex.abs_re_le_norm _).trans_lt (norm_shrink_lt z')) h.1)
      (exp_injOn_abs_lt ((Complex.abs_im_le_norm _).trans_lt (norm_shrink_lt z))
        ((Complex.abs_im_le_norm _).trans_lt (norm_shrink_lt z')) h.2))

theorem injective_mfderiv_torusPlane (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) torusPlane z) := by
  set Ψ : TorusOverHalfSpace → ℂ × ℂ := fun y =>
    (((TorusOverHalfSpace.ofProd.symm y).1 : ℂ), ((TorusOverHalfSpace.ofProd.symm y).2 : ℂ))
  have hΨ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ :=
    (contMDiff_coe_sphere.comp (contMDiff_fst.comp
      TorusOverHalfSpace.ofProd.symm.contMDiff)).prodMk_space
      (contMDiff_coe_sphere.comp (contMDiff_snd.comp TorusOverHalfSpace.ofProd.symm.contMDiff))
  have h := mfderiv_comp z (hΨ.mdifferentiableAt (by simp))
    (contMDiff_torusPlane.mdifferentiableAt (x := z) (by simp))
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (Ψ ∘ torusPlane) z w = 0 :=
    (DFunLike.congr_fun h w).trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) Ψ (torusPlane z))
      hw).trans (map_zero _))
  have he : Ψ ∘ torusPlane = fun u : ℂ =>
      (Complex.exp (((shrink u).re : ℝ) * Complex.I),
        Complex.exp (((shrink u).im : ℝ) * Complex.I)) := funext fun u => by
    simp [Ψ, torusPlane, Circle.coe_exp]
  have hd := (contDiff_shrink.differentiable (by simp) z).hasFDerivAt
  have hder := ((((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp z hd).mul_const
    Complex.I).cexp).prodMk ((((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp z
      hd).mul_const Complex.I).cexp)
  rw [he, mfderiv_eq_fderiv] at h0
  have h1 := (DFunLike.congr_fun hder.fderiv w).symm.trans h0
  refine (injective_iff_map_eq_zero _).1 (injective_fderiv_shrink z) w ?_
  have h2 : Complex.exp (((shrink z).re : ℝ) * Complex.I) •
      Complex.I • (((fderiv ℝ shrink z w).re : ℝ) : ℂ) = 0 := congrArg Prod.fst h1
  have h3 : Complex.exp (((shrink z).im : ℝ) * Complex.I) •
      Complex.I • (((fderiv ℝ shrink z w).im : ℝ) : ℂ) = 0 := congrArg Prod.snd h1
  exact Complex.ext (by simpa [Complex.exp_ne_zero, Complex.I_ne_zero] using h2)
    (by simpa [Complex.exp_ne_zero, Complex.I_ne_zero] using h3)

theorem isPlanarAt_torusOverHalfSpace (y : TorusOverHalfSpace) : Surface.IsPlanarAt y := by
  have h := (Surface.isPlanarAt_homeomorph_iff TorusOverHalfSpace.ofProd.toHomeomorph
    (x := TorusOverHalfSpace.ofProd.symm y)).2 (Surface.isPlanarAt_circle_prod_circle _)
  simpa using h

end

end Sutured.Test
