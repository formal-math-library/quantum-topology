import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelClassHom
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian

/-!
# Charts of a cylinder that keep the heights apart

A change of time with positive derivative into the unit interval is a positive coordinate of the
interval, local at the times inside the interval. Beside it a plane mapped into the surface gives
charts of the cylinder whose derivatives are read factor by factor.

## Main definitions

* `Canon.RowSplit.clock`
* `Canon.RowSplit.boxMap`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.RowSplit

open SegmentMeridian (planeLine planeLine_apply)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A change of time, as a map into the interval. -/
def clock (σ : ℝ → ℝ) (y : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one (σ y)

variable {σ : ℝ → ℝ}

lemma coe_clock (hI : ∀ y, σ y ∈ Icc (0 : ℝ) 1) (y : ℝ) : (clock σ y : ℝ) = σ y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (hI y))

variable (hI : ∀ y, σ y ∈ Icc (0 : ℝ) 1) (hσ : ContDiff ℝ ∞ σ)

include hI hσ

lemma contMDiff_clock : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ (clock σ) :=
  contMDiffOn_univ.1 ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp
    hσ.contMDiff.contMDiffOn fun y _ => hI y)

/-- Read in the line the derivative of a change of time is the derivative of its values. -/
lemma val_differential_clock (y s : ℝ) :
    differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (clock σ y)
      (differential 𝓘(ℝ) (𝓡∂ 1) (clock σ) y s) = deriv σ y * s := by
  have h := differential_comp (I := 𝓘(ℝ)) (J := 𝓡∂ 1) (K := 𝓘(ℝ))
    (g := (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) (f := clock σ) (x := y)
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    ((contMDiff_clock hI hσ y).mdifferentiableAt (by simp))
  rw [show Subtype.val ∘ clock σ = σ from funext (coe_clock hI)] at h
  refine (DFunLike.congr_fun h s).symm.trans ?_
  show mfderiv 𝓘(ℝ) 𝓘(ℝ) σ y s = _
  rw [mfderiv_eq_fderiv, ((hσ.differentiable (by simp) y).hasDerivAt).hasFDerivAt.fderiv]
  exact mul_comm s _

/-- A change of time with positive derivative preserves orientation. -/
lemma preservesOrientationAt_clock {y : ℝ} (hd : 0 < deriv σ y) :
    PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) (clock σ) y := by
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (isOrientationPreserving_intervalVal _) ?_
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    ((contMDiff_clock hI hσ y).mdifferentiableAt (by simp))
  show PreservesOrientation (differential 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ clock σ) y).toLinearMap
    realOrientation realOrientation
  rw [show Subtype.val ∘ clock σ = σ from funext (coe_clock hI),
    preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
    ((hσ.differentiable (by simp) y).hasDerivAt).hasFDerivAt.fderiv, LinearMap.det_ring]
  simpa using hd

omit hI hσ

lemma isInteriorPoint_clock (hI : ∀ y, σ y ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    (𝓡∂ 1).IsInteriorPoint (clock σ y) :=
  Icc_isInteriorPoint_interior (by rw [coe_clock fun y => Ioo_subset_Icc_self (hI y)]; exact hI y)

/-- A map of the plane beside a map of the line, in linear coordinates of space. -/
def boxMap {X : Type} (g : E2 → X) (ι : ℝ → Icc (0 : ℝ) 1) (L : E3 →L[ℝ] E2)
    (l : E3 →L[ℝ] ℝ) (z : E3) : X × Icc (0 : ℝ) 1 :=
  (g (L z), ι (l z))

variable {X : ClosedOrientedManifold 2} {g : E2 → X.carrier} {ι : ℝ → Icc (0 : ℝ) 1}
  {L : E3 →L[ℝ] E2} {l : E3 →L[ℝ] ℝ}

lemma contMDiff_boxMap (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g) (hι : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ ι) :
    ContMDiff (𝓡 3) (collarModel 2) ∞ (boxMap g ι L l) :=
  (hg.comp L.contMDiff).prodMk (hι.comp l.contMDiff)

/-- The derivative of such a map is read factor by factor. -/
lemma differential_boxMap (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g) (hι : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ ι)
    (z : E3) :
    differential (𝓡 3) (collarModel 2) (boxMap g ι L l) z =
      ((differential (𝓡 2) (𝓡 2) g (L z)).comp L).prod
        ((differential 𝓘(ℝ) (𝓡∂ 1) ι (l z)).comp l) :=
  ((((hg (L z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      L.hasFDerivAt.hasMFDerivAt).prodMk
    (((hι (l z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      l.hasFDerivAt.hasMFDerivAt)).mfderiv

/-- With positive factors, in positive coordinates, it is a positive map into the cylinder. -/
lemma preservesOrientationAt_boxMap (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (hgo : IsOrientationPreserving (standardOrientation 2) X.orientation g)
    (hι : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ ι)
    (hιo : ∀ y, PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) ι y)
    (hdet : 0 < LinearMap.det (planeLine.toLinearMap ∘ₗ (L.prod l).toLinearMap)) (z : E3) :
    PreservesOrientationAt (standardOrientation 3) X.cylinderOrientation (boxMap g ι L l) z := by
  have hp : PreservesOrientation planeLine.toLinearMap
      (prodOrientation (euclideanOrientation 2) realOrientation) (euclideanOrientation 3) :=
    Skein.preservesOrientation_plane_line one_pos planeLine.toLinearMap fun x t => by
      simp [planeLine_apply]
  have hLl : PreservesOrientation (L.prod l).toLinearMap (euclideanOrientation 3)
      (prodOrientation (euclideanOrientation 2) realOrientation) :=
    hp.of_comp_left ((preservesOrientation_self_iff_det_pos _ _).2 hdet)
  show PreservesOrientation (differential (𝓡 3) (collarModel 2) (boxMap g ι L l) z).toLinearMap
    (euclideanOrientation 3) (prodOrientation (X.orientation.orient (g (L z)))
      ((ManifoldOrientation.Icc 0 1).orient (ι (l z))))
  rw [differential_boxMap hg hι]
  exact hLl.comp ((hgo (L z)).prodMap (hιo (l z)))

/-- A positive such map at an interior time is a local diffeomorphism. -/
lemma isLocalDiffeomorph_boxMap (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (hgo : IsOrientationPreserving (standardOrientation 2) X.orientation g)
    (hι : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ ι)
    (hιo : ∀ y, PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) ι y)
    (hint : ∀ y, (𝓡∂ 1).IsInteriorPoint (ι y))
    (hdet : 0 < LinearMap.det (planeLine.toLinearMap ∘ₗ (L.prod l).toLinearMap)) :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (boxMap g ι L l) := fun z => by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
    BoundarylessManifold.isInteriorPoint ?_ Filter.univ_mem
    (contMDiff_boxMap hg hι).contMDiffOn
    (preservesOrientationAt_boxMap hg hgo hι hιo hdet z).bijective
  show boxMap g ι L l z ∈ (collarModel 2).interior (X.carrier × Icc (0 : ℝ) 1)
  rw [ModelWithCorners.interior_prod]
  exact ⟨BoundarylessManifold.isInteriorPoint, hint _⟩

end Canon.RowSplit

end
