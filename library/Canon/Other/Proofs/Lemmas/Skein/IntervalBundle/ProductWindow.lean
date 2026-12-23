import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.VerticalShadow.Lift
import Canon.Other.Proofs.Skein.Thickening

/-!
# Windows of a thickened surface over given charts

An immersed plane in a surface carries coordinates of the thickening in which the projection
forgets the third coordinate and the unit vertical vector at height zero is the unit vertical vector
at middle height. They, or those of the mirror image of the plane, are positive, and over every
plane map on which the immersion is injective they give a window.

## Main results

* `Canon.preservesOrientationAt_productChart_or`
* `Canon.exists_fibreWindow_productChart`
* `Canon.framed_productChart_eq_liftPoint`
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

open Skein (thickeningOrientation liftPoint)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {φ : ℝ × ℝ → F}

/-- The coordinates of the thickening over a plane in the surface. -/
def productChart (φ : ℝ × ℝ → F) (q : EuclideanSpace ℝ (Fin 3)) : F × openUnitInterval :=
  (φ (planeProj q), ⟨Real.sigmoid (4 * q 2), Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)

/-- The mirror image of the plane in the second axis. -/
def planeMirror : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] lemma planeMirror_apply (z : ℝ × ℝ) : planeMirror z = (-z.1, z.2) := rfl

/-- The mirror image of space in the plane of the second and third axes. -/
def spaceMirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((ContinuousLinearEquiv.piCongrRight fun i : Fin 3 =>
    if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm) |> (EuclideanSpace.equiv (Fin 3) ℝ).trans

lemma spaceMirror_apply (q : EuclideanSpace ℝ (Fin 3)) :
    spaceMirror q = !₂[-q 0, q 1, q 2] := by
  ext i; fin_cases i <;> simp [spaceMirror]

omit [TopologicalSpace F] in
lemma productChart_comp_planeMirror :
    productChart (φ ∘ planeMirror) = productChart φ ∘ spaceMirror := by
  funext q
  simp [productChart, planeProj, spaceMirror_apply]

omit [TopologicalSpace F] in
/-- Over a shear without vertical part the coordinates are those of the composite. -/
lemma productChart_comp_verticalShear (P : ℝ × ℝ → ℝ × ℝ) :
    productChart φ ∘ verticalShear P (fun _ => 0) 1 = productChart (φ ∘ P) := by
  funext q
  refine Prod.ext (congrArg φ (planeProj_verticalShear q)) (Subtype.ext ?_)
  simp [productChart, verticalShear]

variable (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ)
include hφ

/-- The coordinates are smooth. -/
lemma contMDiff_productChart : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ)) ∞ (productChart φ) :=
  (hφ.comp contDiff_planeProj.contMDiff).prodMk
    ((ContMDiff.subtypeVal_comp_iff _ _).1
      (((contDiff_sigmoid.of_le le_top).comp
        (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3)).contDiff)).contMDiff))

/-- The differential of the coordinates. -/
lemma mfderiv_productChart (q v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) (productChart φ) q v : E × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (planeProj q) (planeProj v),
        Real.sigmoid (4 * q 2) * (1 - Real.sigmoid (4 * q 2)) * (4 * v 2)) := by
  set h : EuclideanSpace ℝ (Fin 3) → openUnitInterval := fun q =>
    ⟨Real.sigmoid (4 * q 2), Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  set r : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => Real.sigmoid (4 * q 2)
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ r := ((contDiff_sigmoid.of_le le_top).comp
    (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3)).contDiff)).contMDiff
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h := (ContMDiff.subtypeVal_comp_iff _ _).1 hr
  have hp : ContMDiff (𝓡 3) I ∞ (φ ∘ planeProj) := hφ.comp contDiff_planeProj.contMDiff
  rw [show productChart φ = fun q => ((φ ∘ planeProj) q, h q) from rfl,
    mfderiv_prodMk (hp.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))]
  refine Prod.ext ?_ ?_
  · show mfderiv (𝓡 3) I (φ ∘ planeProj) q v = _
    let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
    rw [mfderiv_comp q (hφ.mdifferentiableAt (by simp))
      (contDiff_planeProj.contMDiff.mdifferentiableAt (n := ∞) (by simp)),
      mfderiv_eq_fderiv, show planeProj = ⇑P from rfl, P.fderiv]
    rfl
  · show mfderiv (𝓡 3) 𝓘(ℝ) h q v = _
    have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) (h q) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have e := mfderiv_comp q hval (hh.mdifferentiableAt (by simp))
    rw [mfderiv_opens_val] at e
    have e' := DFunLike.congr_fun e v
    have hd : HasFDerivAt r ((Real.sigmoid (4 * q 2) * (1 - Real.sigmoid (4 * q 2))) •
        ((4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) q :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.sigmoid)
        (f := fun x : EuclideanSpace ℝ (Fin 3) => 4 * x 2) q (Real.hasDerivAt_sigmoid (4 * q 2))
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul 4)
    refine Eq.trans ?_ (e'.symm.trans ?_)
    · rfl
    · refine (DFunLike.congr_fun ((mfderiv_eq_fderiv (f := r) (x := q)).trans hd.fderiv) v).trans ?_
      rfl

/-- At height zero the coordinates frame the vertical vector as the unit one at middle height. -/
lemma framed_productChart_eq_liftPoint {q v : EuclideanSpace ℝ (Fin 3)} (h2 : q 2 = 0)
    (hv : planeProj v = 0) (hv2 : v 2 = 1) :
    Skein.LineKink.framed (I.prod 𝓘(ℝ)) (productChart φ) (q, v) =
      liftPoint I (φ (planeProj q)) middleHeight 1 := by
  refine TotalSpace.ext ?_ (heq_of_eq ?_)
  · refine Prod.ext rfl (Subtype.ext ?_)
    show Real.sigmoid (4 * q 2) = _
    rw [h2, mul_zero, Real.sigmoid_zero]
    norm_num [middleHeight]
  · show (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) (productChart φ) q v : E × ℝ) = ((0 : E), (1 : ℝ))
    rw [mfderiv_productChart hφ, hv, h2, hv2, mul_zero, Real.sigmoid_zero]
    exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (planeProj q))) (by norm_num)

variable (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z)) [FiniteDimensional ℝ E]
  (hE : finrank ℝ E = 2)
include hd hE

/-- The differential of the coordinates is bijective. -/
lemma bijective_differential_productChart (q : EuclideanSpace ℝ (Fin 3)) :
    Bijective (differential (𝓡 3) (I.prod 𝓘(ℝ)) (productChart φ) q) := by
  have hinj : Injective (differential (𝓡 3) (I.prod 𝓘(ℝ)) (productChart φ) q) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) (productChart φ) q v : E × ℝ) = 0 := hv
    rw [mfderiv_productChart hφ] at hv'
    have h0 : planeProj v = 0 := hd _ ((congrArg Prod.fst hv').trans (map_zero _).symm)
    have hs : Real.sigmoid (4 * q 2) * (1 - Real.sigmoid (4 * q 2)) * (4 * v 2) = 0 :=
      congrArg Prod.snd hv'
    have h2 : v 2 = 0 := by
      have := Real.sigmoid_pos (4 * q 2)
      have := sub_pos.2 (Real.sigmoid_lt_one (4 * q 2))
      simpa [this.ne', (Real.sigmoid_pos (4 * q 2)).ne'] using hs
    simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    ext i; fin_cases i
    exacts [h0.1, h0.2, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential (𝓡 3) (I.prod 𝓘(ℝ)) (productChart φ) q).toLinearMap)
    (by simp [hE])).1 hinj⟩

variable [IsManifold I ∞ F] (o : ManifoldOrientation I F)

/-- The coordinates over a plane or over its mirror image are positive. -/
theorem preservesOrientationAt_productChart_or :
    PreservesOrientationAt (standardOrientation 3) (thickeningOrientation o) (productChart φ) 0 ∨
      PreservesOrientationAt (standardOrientation 3) (thickeningOrientation o)
        (productChart (φ ∘ planeMirror)) 0 := by
  refine (preservesOrientationAt_or_neg (o := standardOrientation 3)
    (o' := thickeningOrientation o) (bijective_differential_productChart hφ hd hE 0)).imp_right
    fun h => ?_
  have hm : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3)
      spaceMirror 0 := by
    have hb : Bijective (differential (𝓡 3) (𝓡 3) spaceMirror 0) := by
      rw [Skein.Closure.differential_eq_fderiv, spaceMirror.fderiv]
      exact spaceMirror.bijective
    refine (preservesOrientationAt_or_neg hb).resolve_left fun h => ?_
    have := (preservesOrientation_self_iff_det_pos _ _).1 h
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three] at this
    simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv, spaceMirror.fderiv, b,
      spaceMirror_apply] at this
    linarith
  rw [productChart_comp_planeMirror]
  exact PreservesOrientationAt.comp (o' := -standardOrientation 3)
    (by rw [map_zero]; exact preservesOrientationAt_neg_left_iff.2 h) hm
    ((contMDiff_productChart hφ).mdifferentiableAt (by simp))
    (spaceMirror.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- **A window over a plane.** Positive coordinates over a plane make a window over every plane
map on which the plane does not overlap itself. -/
theorem exists_fibreWindow_productChart [I.Boundaryless]
    (h0 : PreservesOrientationAt (standardOrientation 3) (thickeningOrientation o)
      (productChart φ) 0)
    {P : ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hinj : Injective (φ ∘ P))
    (hPd : ∀ z, Injective (fderiv ℝ P z))
    (hdet : 0 < (fderiv ℝ P 0 (1, 0)).1 * (fderiv ℝ P 0 (0, 1)).2 -
      (fderiv ℝ P 0 (1, 0)).2 * (fderiv ℝ P 0 (0, 1)).1) :
    ∃ W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F),
      W.base = φ ∘ P ∧ W.space = productChart (φ ∘ P) := by
  have hφP : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (φ ∘ P) := hφ.comp hP.contMDiff
  have hdP : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (φ ∘ P) z) := fun z => by
    rw [mfderiv_comp z (hφ.mdifferentiableAt (by simp))
      (hP.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    refine (hd _).comp ?_
    rw [mfderiv_eq_fderiv]
    exact hPd z
  set S := verticalShear P (fun _ => 0) 1
  have hS : ContDiff ℝ ∞ S := contDiff_verticalShear hP contDiff_const
  have hS0 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) S 0 := by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv, S,
      fderiv_verticalShear_apply hP contDiff_const, b, planeProj, Prod.mk_zero_zero]
    linarith
  have hat : PreservesOrientationAt (standardOrientation 3) (thickeningOrientation o)
      (productChart (φ ∘ P)) 0 := by
    rw [← productChart_comp_verticalShear]
    exact PreservesOrientationAt.comp
      (PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (contMDiff_productChart hφ y).of_le (by simp))
        (fun y _ => bijective_differential_productChart hφ hd hE y) (mem_univ 0) h0
        (mem_univ (S 0))) hS0
      ((contMDiff_productChart hφ).mdifferentiableAt (by simp))
      (hS.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  refine ⟨⟨φ ∘ P, productChart (φ ∘ P), ⟨hφP, hinj, fun z =>
    ⟨BoundarylessManifold.isInteriorPoint, hdP z⟩⟩,
    Skein.isPositiveEmbedding_of_isOrientationPreserving (contMDiff_productChart hφP)
      (fun a b e => ?_) fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (contMDiff_productChart hφP y).of_le (by simp))
        (fun y _ => bijective_differential_productChart hφP hdP hE y) (mem_univ 0) hat
        (mem_univ q),
    fun q => rfl, ?_⟩, rfl, rfl⟩
  · have h1 : planeProj a = planeProj b := hinj (congrArg Prod.fst e)
    have h2 : 4 * a 2 = 4 * b 2 :=
      Real.sigmoid_injective (congrArg (fun y => ((y.2 : openUnitInterval) : ℝ)) e)
    simp only [planeProj, Prod.ext_iff] at h1
    ext i; fin_cases i
    exacts [h1.1, h1.2, show a 2 = b 2 by linarith]
  · refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, rfl⟩) ?_
    rintro ⟨x, u⟩ ⟨z, rfl⟩
    refine ⟨!₂[z.1, z.2, MobiusBand.logit u / 4], Prod.ext ?_ (Subtype.ext ?_)⟩
    · simp [productChart, planeProj]
    · simp [productChart, mul_div_cancel₀, MobiusBand.sigmoid_logit]

end Canon

end
