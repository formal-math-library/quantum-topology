import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CoreIntegrality

/-!
# All simple curves of a planar region are integral as soon as the core is

By the smooth Schoenflies theorem every simple closed curve of a planar region is made round by a
diffeomorphism of the plane, so its class is the image of the class of the core.
-/

noncomputable section

open Set Function Metric Complex
open scoped Manifold ContDiff Real

namespace Canon.BHMVPlanar

open PlaneCurves (IsLoop)
open Skein.Plumbing (radiusSq)

variable {U : TopologicalSpace.Opens (ℝ × ℝ)}

/-- A simple closed curve of an open subset of the plane as a loop in the complex plane. -/
lemma isLoop_parameter (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) :
    IsLoop fun t => equivRealProdCLM.symm (γ t : ℝ × ℝ) := by
  have hval : ContDiff ℝ ∞ fun t => (γ t : ℝ × ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp γ.contMDiff_toFun)
  refine ⟨equivRealProdCLM.symm.contDiff.comp hval, fun t => by simp only [γ.periodic t],
    fun a b h => γ.injective_mod a b (Subtype.ext (equivRealProdCLM.symm.injective h)),
    fun t h => γ.immersion t ?_⟩
  have hd : HasDerivAt (fun t => (γ t : ℝ × ℝ))
      (deriv (fun t => (γ t : ℝ × ℝ)) t) t := (hval.differentiable (by simp) t).hasDerivAt
  have he : deriv (fun t => equivRealProdCLM.symm (γ t : ℝ × ℝ)) t =
      equivRealProdCLM.symm (deriv (fun t => (γ t : ℝ × ℝ)) t) :=
    (equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd).deriv
  rw [he, map_eq_zero_iff _ equivRealProdCLM.symm.injective] at h
  rw [h] at hd
  have hc := mfderiv_comp_apply (g := (Subtype.val : U → ℝ × ℝ)) (f := γ.toFun) t
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (1 : ℝ)
  have h0 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val ∘ γ.toFun) t (1 : ℝ) = 0 := by
    rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val ∘ γ.toFun) t = _ from
      hd.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact one_smul ℝ (0 : ℝ × ℝ)
  have hinjv : Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) (γ t)) :=
    ((U.isLocalDiffeomorph_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) (γ t)).mfderivToContinuousLinearEquiv
      one_ne_zero).injective
  exact hinjv ((hc.symm.trans h0).trans (map_zero _).symm)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- If the class of the core is integral in the quotient algebra of the region of genus one, the
class of every simple closed curve is integral in the quotient algebra of its planar region. -/
theorem isIntegral_flatLift
    (hcore : IsIntegral R (Ideal.Quotient.mk (regionIdeal 1 R A)
      (SkeinAlgebra.mk _ R A coreCurve.flatLift)))
    {n : ℕ} (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (planarRegion n)) :
    IsIntegral R (Ideal.Quotient.mk (regionIdeal n R A) (SkeinAlgebra.mk _ R A γ.flatLift)) := by
  obtain ⟨T, -, hT⟩ := (isLoop_parameter γ).exists_motion_image_sphere
  let e := equivRealProdCLM
  let a : ℝ × ℝ → ℂ := fun q => (2 / 3 : ℝ) • e.symm (q - holeCentre)
  let b : ℂ → ℝ × ℝ := fun z => e ((3 / 2 : ℝ) • z) + holeCentre
  have hab : LeftInverse b a := fun q => by
    simp only [a, b, smul_smul]
    norm_num
  have hba : RightInverse b a := fun z => by
    simp only [a, b, add_sub_cancel_right, e.symm_apply_apply, smul_smul]
    norm_num
  have hnorm : ∀ q, ‖a q‖ = 1 ↔ radiusSq (q - holeCentre) = 9 / 4 := fun q => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    simp only [a, norm_smul, mul_pow, Complex.sq_norm, normSq_apply, Real.norm_eq_abs, sq_abs]
    simp [e, radiusSq]
    constructor <;> intro h <;> linarith
  have ha : a '' {q | radiusSq (q - holeCentre) = 9 / 4} = sphere 0 1 := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hnorm q).2 hq
    · exact fun hz => ⟨b z, (hnorm _).1 (by rw [hba z]; exact hz), hba z⟩
  refine isIntegral_flatLift_of_diffeomorphism hcore γ (h := e ∘ T.toFun 1 ∘ a)
    (l := b ∘ T.invFun 1 ∘ e.symm)
    (e.contDiff.comp ((contMDiff_iff_contDiff.1 (T.contMDiff_toFun_apply 1)).comp
      ((e.symm.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _)))
    (((e.contDiff.comp (contDiff_id.const_smul _)).add contDiff_const).comp
      ((contMDiff_iff_contDiff.1 (T.contMDiff_invFun.comp
        (contMDiff_const.prodMk contMDiff_id))).comp e.symm.contDiff))
    (fun q => by simp [T.left_inv, hab q]) (fun q => by simp [hba _, T.right_inv]) ?_
  rw [image_comp, image_comp, ha, hT, ← range_comp, SimpleClosedCurve.range, ← range_comp]
  exact congrArg Set.range (funext fun t => e.apply_symm_apply _)

end Canon.BHMVPlanar
