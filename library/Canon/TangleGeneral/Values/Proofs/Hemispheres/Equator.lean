import Canon.TangleGeneral.Values.Proofs.Hemispheres.Glue
import Canon.TangleGeneral.Values.Proofs.Hemispheres.PoleFraming

/-!
# The band retracts onto the equator

Between the poles the sphere of one dimension more retracts along meridians onto its equator,
where the normal planes are those of the smaller sphere in the hyperplane.  So the tangles labelled
in the band are, up to weak equivalence, those labelled by the equator.

## Main definitions

* `TangleGeneral.Values.bandSet`: the points between the poles, and `bandRetraction`.
* `TangleGeneral.Values.equatorToBand`: tangles labelled by the equator, in the band.

## Main results

* `TangleGeneral.Values.spherePlane_equatorPoint`: the planes on the equator.
* `TangleGeneral.Values.isWeakEquivalence_equatorToBand`: a weak equivalence on every level.
-/

open CategoryTheory Metric unitInterval HigherTangle TangleGeneral.Local TangleGeneral.Labels
open TangleGeneral.Slices (inclTime)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- **The planes on the equator** are those of the smaller sphere, in the hyperplane. -/
theorem spherePlane_equatorPoint (p : RadiusSphere m) :
    spherePlane c (m + 1) (equatorPoint m p) =
      Slices.includePlane (inclTime 0 ((c + 1) + m)) (spherePlane c m p) :=
  (spherePlane_eq_capTurn c m (q := p) (t := 0) one_ne_zero
    (by simp [equatorPoint, radiusEmbed_equatorVector, turnVector])).trans (capTurn_zero c m p)

/-- **The points between the poles.** -/
def bandSet : Set (RadiusSphere (m + 1)) :=
  offPole (m + 1) (southPole (m + 1)) ∩ offPole (m + 1) (northPole (m + 1))

/-- The first coordinates of a vector. -/
def equatorCoord : EuclideanSpace ℝ (Fin (m + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- The coordinates it keeps. -/
theorem equatorCoord_apply (w : EuclideanSpace ℝ (Fin (m + 1 + 1))) (i : Fin (m + 1)) :
    equatorCoord m w i = w i.castSucc := by
  simp [equatorCoord, Finset.sum_apply, WithLp.ofLp_sum, Pi.single_apply]

/-- A vector is its first coordinates and its last. -/
theorem equatorVector_add_last (w : EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    equatorVector m (equatorCoord m w) +
      w (Fin.last (m + 1)) • EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) = w := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [equatorVector_last]
  · simp [equatorVector_castSucc, equatorCoord_apply]

/-- Between the poles some first coordinate is not zero. -/
theorem equatorCoord_ne_zero (x : bandSet m) : equatorCoord m x.1.1 ≠ 0 := fun h => by
  have e := equatorVector_add_last m x.1.1
  rw [h, map_zero, zero_add] at e
  have hn := congrArg norm e
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_eq_of_mem_sphere,
    Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).1 hn with h₁ | h₁
  · exact x.2.1 (by rw [← e, h₁, one_smul]; exact (neg_neg _).symm)
  · exact x.2.2 (by rw [← e, h₁, neg_one_smul]; rfl)

/-- The meridian from a point between the poles to the equator. -/
def meridianVector (q : I × bandSet m) : EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  equatorVector m (equatorCoord m q.2.1.1) + ((1 - (q.1 : ℝ)) * q.2.1.1 (Fin.last (m + 1))) •
    EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)

/-- Its first coordinates do not change. -/
theorem equatorCoord_meridianVector (q : I × bandSet m) :
    equatorCoord m (meridianVector m q) = equatorCoord m q.2.1.1 := by
  ext i
  simp [meridianVector, equatorCoord_apply, equatorVector_castSucc]

/-- It has no zero. -/
theorem meridianVector_ne_zero (q : I × bandSet m) : meridianVector m q ≠ 0 := fun h =>
  equatorCoord_ne_zero m q.2 (by rw [← equatorCoord_meridianVector, h, map_zero])

/-- Normalised it stays between the poles. -/
theorem meridian_mem (q : I × bandSet m) :
    ∃ h : ‖meridianVector m q‖⁻¹ • meridianVector m q ∈
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1,
      (⟨_, h⟩ : RadiusSphere (m + 1)) ∈ bandSet m := by
  refine ⟨mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (meridianVector_ne_zero m q))]), ?_, ?_⟩ <;>
  · intro h
    have e := congrArg (equatorCoord m) h
    simp only [map_smul, equatorCoord_meridianVector] at e
    refine equatorCoord_ne_zero m q.2 ((smul_eq_zero.1 (e.trans ?_)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (meridianVector_ne_zero m q))))
    ext i
    simp [equatorCoord_apply, northPole, southPole]

/-- **The band retracts along the meridians.** -/
def bandRetraction : C(I × bandSet m, bandSet m) where
  toFun q := ⟨⟨_, (meridian_mem m q).1⟩, (meridian_mem m q).2⟩
  continuous_toFun := by
    have hw : Continuous (meridianVector m) := by
      unfold meridianVector
      fun_prop
    exact (((hw.norm.inv₀ fun q => norm_ne_zero_iff.2 (meridianVector_ne_zero m q)).smul
      hw).subtype_mk _).subtype_mk _

/-- The equator lies between the poles. -/
theorem equatorPoint_mem (p : RadiusSphere m) : equatorPoint m p ∈ bandSet m := by
  constructor <;>
  · intro h
    have := congrArg (fun w => w (Fin.last (m + 1))) h
    simp [equatorPoint, equatorVector_last, northPole, southPole] at this

/-- The equator, in the band. -/
def equatorBand : C(RadiusSphere m, bandSet m) where
  toFun p := ⟨equatorPoint m p, equatorPoint_mem m p⟩
  continuous_toFun := (equatorPoint m).continuous.subtype_mk _

/-- The point of the equator below a point of the band. -/
def bandToEquator : C(bandSet m, RadiusSphere m) where
  toFun x := ⟨‖equatorCoord m x.1.1‖⁻¹ • equatorCoord m x.1.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (equatorCoord_ne_zero m x))])⟩
  continuous_toFun := by
    have hw : Continuous fun x : bandSet m => equatorCoord m x.1.1 := by fun_prop
    exact ((hw.norm.inv₀ fun x => norm_ne_zero_iff.2 (equatorCoord_ne_zero m x)).smul
      hw).subtype_mk _

/-- It is left inverse to the inclusion of the equator. -/
theorem bandToEquator_equatorBand (p : RadiusSphere m) :
    bandToEquator m (equatorBand m p) = p := by
  have e : equatorCoord m (equatorVector m p.1) = p.1 := by
    ext i
    simp [equatorCoord_apply, equatorVector_castSucc]
  refine Subtype.ext ?_
  change ‖equatorCoord m (equatorVector m p.1)‖⁻¹ • equatorCoord m (equatorVector m p.1) = p.1
  rw [e, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- The retraction starts at the identity, ends on the equator and fixes it. -/
theorem bandRetraction_spec (x : bandSet m) (t : I) (p : RadiusSphere m) :
    bandRetraction m (0, x) = x ∧ bandRetraction m (1, x) = equatorBand m (bandToEquator m x) ∧
      bandRetraction m (t, equatorBand m p) = equatorBand m p := by
  refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_),
    Subtype.ext (Subtype.ext ?_)⟩
  · change ‖meridianVector m (0, x)‖⁻¹ • meridianVector m (0, x) = x.1.1
    rw [show meridianVector m (0, x) = x.1.1 by
      simpa [meridianVector] using equatorVector_add_last m x.1.1,
      norm_eq_of_mem_sphere, inv_one, one_smul]
  · change ‖meridianVector m (1, x)‖⁻¹ • meridianVector m (1, x) =
      equatorVector m (‖equatorCoord m x.1.1‖⁻¹ • equatorCoord m x.1.1)
    simp [meridianVector, norm_equatorVector]
  · change ‖meridianVector m (t, equatorBand m p)‖⁻¹ • meridianVector m (t, equatorBand m p) =
      equatorVector m p.1
    rw [show meridianVector m (t, equatorBand m p) = equatorVector m p.1 by
      have e : equatorCoord m (equatorVector m p.1) = p.1 := by
        ext i
        simp [equatorCoord_apply, equatorVector_castSucc]
      simp [meridianVector, equatorBand, equatorPoint, equatorVector_last, e],
      norm_equatorVector, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- The labels of the equator. -/
abbrev equatorPlane : C(RadiusSphere m, RealGrassmannian (0 + (c + 1))
    (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((c + 1) + (m + 1))))) :=
  (spherePlane c (m + 1)).comp (equatorPoint m)

/-- The tangles labelled over the band, as tangles with labels in it. -/
def toBandSub : Labelled (pathStart ((spherePlane c (m + 1)).restrict (bandSet m))) ⟶
    (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).toDiagram :=
  toPathLabelSub (spherePlane c (m + 1)) (bandSet m)

/-- They are the same tangles. -/
theorem isIso_toBandSub : IsIso (toBandSub c m) :=
  isIso_toPathLabelSub (spherePlane c (m + 1)) (bandSet m)

/-- **The tangles labelled by the equator, in the band.** -/
def equatorToBand : Labelled (pathStart (equatorPlane c m)) ⟶
    (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).toDiagram :=
  Labelled.map (pathMap (π' := (spherePlane c (m + 1)).restrict (bandSet m)) (equatorBand m)
    fun _ => rfl) (fun _ => rfl) ≫ toBandSub c m

/-- **It is a weak equivalence on every level.** -/
theorem isWeakEquivalence_equatorToBand
    (K : (Fin ((c + 1) + (m + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((equatorToBand c m).app K) := by
  rw [equatorToBand, NatTrans.comp_app]
  have := isIso_toBandSub c m
  exact (isWeakEquivalence_pathMap_of_retraction (π' := equatorPlane c m) (equatorBand m)
    (fun _ => rfl) (bandToEquator m) (bandToEquator_equatorBand m) (bandRetraction m)
    (fun x => (bandRetraction_spec m x 0 (centre m)).1)
    (fun x => (bandRetraction_spec m x 0 (centre m)).2.1)
    (fun t p => (bandRetraction_spec m (equatorBand m p) t p).2.2) K).comp
      (HigherCat.isWeakEquivalence_of_isIso ((toBandSub c m).app K))

end TangleGeneral.Values
