/-
Tests for the mirror image of a tubular neighbourhood of a knot of the 3-sphere.
-/
import Canon.Published3.Knot.MirrorNeighbourhood
import Canon.Knot.Quandle.Sanity
import Canon.Knot.SphereMirror
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Tests for `Published3.mirrorNeighbourhood` and `Published3.mirrorExterior`

* The mirror image of an oriented tubular neighbourhood of a knot is an oriented tubular
  neighbourhood of the mirror image of the knot; without the reflection of the disc factor it is
  not.
* Example: every smooth knot has an oriented tubular neighbourhood whose mirror image is one of the
  knot `Knot.Link.sphereMirror`.
* Taking the mirror image twice gives the neighbourhood back.
* The homeomorphism of the exteriors is the reflection.  It carries the boundary torus to the
  boundary torus, the circles parallel to the knot to such circles with the same direction, and the
  meridian circles to meridian circles with the opposite direction.
-/

namespace Published3

namespace MirrorNeighbourhoodSanity

open Metric Knot
open scoped Manifold

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The reflection of the sphere on the cone over a solid torus. -/
theorem solidTorusCone_mirrorReflection_comp
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : EuclideanSpace ℝ (Fin 4)) :
    solidTorusCone (mirrorReflection ∘ ν) u =
      SphereDegree.coordReflection 2 (solidTorusCone ν u) := by
  unfold solidTorusCone
  split_ifs
  · rw [map_smul]
    rfl
  · rw [map_zero]

/-- Reflecting the sphere and the disc factor keeps a solid torus orientation-preserving. -/
theorem preservesOrientation_mirrorReflection
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : PreservesOrientation ν) : PreservesOrientation (mirrorReflection ∘ ν ∘ discMirror) := by
  refine preservesOrientation_iff_solidTorusCone.2 fun u h0 hu => ?_
  let R : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (SphereDegree.coordReflection (2 : Fin 4)).toContinuousLinearEquiv
  let D : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (SphereDegree.coordReflection (3 : Fin 4)).toContinuousLinearEquiv
  have hD (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) : D v i = if i = 3 then -v i else v i :=
    SphereDegree.coordReflection_apply _ _ _
  have hF : IsOrientationPreservingAt (solidTorusCone ν) (D u) :=
    preservesOrientation_iff_solidTorusCone.1 h _ (by simpa [hD] using h0) (by simpa [hD] using hu)
  have hdet : (0 : ℝ) < ((R : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    change (0 : ℝ) < LinearMap.det ((SphereDegree.coordReflection (2 : Fin 4)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) *
      LinearMap.det ((SphereDegree.coordReflection (3 : Fin 4)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    rw [SphereDegree.det_coordReflection, SphereDegree.det_coordReflection]
    norm_num
  have key := (hF.conj R).comp (g := R ∘ D)
    (ContinuousLinearMap.isOrientationPreservingAt_of_det_pos _ hdet u)
  refine key.congr (Filter.Eventually.of_forall fun v => ?_)
  change R (solidTorusCone ν (R.symm (R (D v)))) = _
  rw [R.symm_apply_apply, solidTorusCone_mirrorReflection_comp, solidTorusCone_comp_discMirror]
  rfl

/-- **The mirror image of an oriented tubular neighbourhood** of a knot is an oriented tubular
neighbourhood of the mirror image of the knot. -/
theorem isOrientedNeighbourhood_mirrorNeighbourhood (h : IsOrientedNeighbourhood k ν) :
    IsOrientedNeighbourhood (mirrorReflection ∘ k) (mirrorNeighbourhood ν) where
  isOpenEmbedding := mirrorReflection.isOpenEmbedding.comp <| h.isOpenEmbedding.comp
    ((Homeomorph.refl Circle).prodCongr Complex.conjCLE.toHomeomorph).isOpenEmbedding
  core z := by simp [mirrorNeighbourhood, h.core]
  preservesOrientation := by
    have e := preservesOrientation_mirrorReflection h.preservesOrientation
    exact e

/-- Non-example. The image of an oriented neighbourhood under the reflection alone, without the
reflection of the disc factor, is not oriented. -/
theorem not_isOrientedNeighbourhood_mirrorReflection (h : IsOrientedNeighbourhood k ν) :
    ¬ IsOrientedNeighbourhood (mirrorReflection ∘ k) (mirrorReflection ∘ ν) := by
  have e := (isOrientedNeighbourhood_mirrorNeighbourhood h).not_comp_conj
  simpa [mirrorNeighbourhood, Function.comp_def] using e

/-- The reflection carries a smooth link to its mirror image. -/
theorem mirrorReflection_apply_link {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) (t : ℝ) :
    mirrorReflection (L i t) = L.sphereMirror i t := by
  refine Subtype.ext (PiLp.ext fun j => ?_)
  change SphereDegree.coordReflection 2 (L i t : EuclideanSpace ℝ (Fin 4)) j =
    sphereMirrorMap (L i t : EuclideanSpace ℝ (Fin 4)) j
  rw [SphereDegree.coordReflection_apply, sphereMirrorMap_apply]
  fin_cases j <;> simp

/-- Example. Every smooth knot of the 3-sphere has an oriented tubular neighbourhood, and its mirror
image is an oriented tubular neighbourhood of the mirror image of the knot. -/
theorem exists_isOrientedNeighbourhood_sphereMirror
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ ν, IsOrientedNeighbourhood (fun z : Circle => K 0 (Complex.arg (z : ℂ))) ν ∧
      IsOrientedNeighbourhood (fun z : Circle => K.sphereMirror 0 (Complex.arg (z : ℂ)))
        (mirrorNeighbourhood ν) := by
  obtain ⟨ν, h⟩ := exists_isOrientedNeighbourhood K
  refine ⟨ν, h, ?_⟩
  rw [← show mirrorReflection ∘ (fun z : Circle => K 0 (Complex.arg (z : ℂ))) =
    fun z : Circle => K.sphereMirror 0 (Complex.arg (z : ℂ)) from
      funext fun z => mirrorReflection_apply_link K 0 _]
  exact isOrientedNeighbourhood_mirrorNeighbourhood h

/-- The reflection of the sphere is an involution. -/
theorem mirrorReflection_mirrorReflection (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mirrorReflection (mirrorReflection x) = x :=
  Subtype.ext (Submodule.reflection_reflection _ _)

/-- Taking the mirror image twice gives the neighbourhood back. -/
theorem mirrorNeighbourhood_mirrorNeighbourhood
    (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mirrorNeighbourhood (mirrorNeighbourhood ν) = ν := by
  funext p
  simp [mirrorNeighbourhood, mirrorReflection_mirrorReflection]

/-- **Value.** The homeomorphism of the exteriors is the reflection: a point `ν (z, w)` outside the
open unit disc bundle goes to the point `(z, w̄)` of the mirror image. -/
theorem mirrorExterior_apply (x : neighbourhoodExterior ν) {z : Circle} {w : ℂ}
    (hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (z, w)) :
    (mirrorExterior ν x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = mirrorReflection x ∧
      (mirrorExterior ν x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        mirrorNeighbourhood ν (z, (starRingEnd ℂ) w) := by
  refine ⟨rfl, ?_⟩
  change mirrorReflection x = _
  rw [hx, mirrorNeighbourhood, Complex.conj_conj]

/-- The boundary torus goes to the boundary torus. -/
theorem mirrorExterior_image_neighbourhoodBoundary :
    mirrorExterior ν '' neighbourhoodBoundary ν =
      neighbourhoodBoundary (mirrorNeighbourhood ν) := by
  ext y
  constructor
  · rintro ⟨x, ⟨⟨z, w⟩, hw, hx⟩, rfl⟩
    exact ⟨(z, (starRingEnd ℂ) w), (Complex.norm_conj w).trans hw,
      (mirrorExterior_apply x hx.symm).2.symm⟩
  · rintro ⟨⟨z, w⟩, hw, hy⟩
    refine ⟨(mirrorExterior ν).symm y, ⟨(z, (starRingEnd ℂ) w), (Complex.norm_conj w).trans hw, ?_⟩,
      (mirrorExterior ν).apply_symm_apply y⟩
    refine mirrorReflection.injective (hy.trans ?_)
    exact (congrArg Subtype.val ((mirrorExterior ν).apply_symm_apply y)).symm

/-- **The circles on the boundary torus.** The circle `t ↦ ν (exp (it) z, w)` parallel to the knot
goes to such a circle of the mirror image with the same direction, and the meridian circle
`t ↦ ν (z, exp (it) w)` to a meridian circle with the opposite direction. -/
theorem mirrorReflection_circles (z w : Circle) (t : ℝ) :
    mirrorReflection (ν (Circle.exp t * z, w)) =
        mirrorNeighbourhood ν (Circle.exp t * z, ((w⁻¹ : Circle) : ℂ)) ∧
      mirrorReflection (ν (z, ((Circle.exp t * w : Circle) : ℂ))) =
        mirrorNeighbourhood ν (z, ((Circle.exp (-t) * w⁻¹ : Circle) : ℂ)) := by
  constructor
  · rw [mirrorNeighbourhood, Circle.coe_inv_eq_conj, Complex.conj_conj]
  · rw [mirrorNeighbourhood, Circle.exp_neg, ← mul_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

end MirrorNeighbourhoodSanity

end Published3
