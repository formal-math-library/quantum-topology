import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureStep
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured

/-!
# The twists act on the picture functional by matrices

A half turn about two of the punctures, pushed into space, is the half turn of space in the middle
of the closures, so the picture functional turns it into the matrix of the half turn on the
states. A twist, the square of a half turn, becomes the monodromy in one basis, up to a scalar.

## Main results

* `Canon.FourPuncturedSphere.stepMatrix_mul_pictureFunctional`;
* `Canon.FourPuncturedSphere.exists_pictureFunctional_twist`.
-/

noncomputable section

open Set Bundle Matrix
open scoped Manifold ContDiff Topology

namespace Canon.FourPuncturedSphere

open QuantumRep Skein Skein.PlanePicture
open SpaceBracket (push)

/-- Space turned carries the thickened punctured plane as the half turn of the plane does. -/
theorem flatTurn_comp_collarPlane {c : ℝ} (hc : IsTurnCentre c) :
    (flatTurn c (1 / 2)).toFun 1 ∘ collarPlane =
      collarPlane ∘ Prod.map (puncturedMap (halfTurn Manifold.planeOrientation hc)) id := by
  funext x
  show (heightTurn c _ contDiff_const).toFun 1 (pictureEquiv (pushOff x.1, collarHeight x.2)) =
    pictureEquiv (pushOff (turnPath c (1 / 2) x.1), collarHeight x.2)
  have hv := Prod.ext_iff.1 ((pictureEquiv_symm_apply _).symm.trans
    (pictureEquiv.symm_apply_apply ((pushOff x.1, collarHeight x.2) : ℂ × ℝ)))
  rw [turnPath_half_pushOff hc (Finset.mem_coe.not.1 x.1.2), heightTurn_one_apply,
    show planeCoord (pictureEquiv (pushOff x.1, collarHeight x.2)) = pushOff x.1 from hv.1,
    show pictureEquiv (pushOff x.1, collarHeight x.2) 2 = collarHeight x.2 from hv.2]

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The framed points of a link of the thickened punctured plane, in space. -/
def spatialPoints (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (puncturedOpens points × openUnitInterval)) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) collarPlane '' L.support

/-- In space the framed points lie in the middle slab. -/
theorem abs_height_spatialPoints
    {L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (puncturedOpens points × openUnitInterval)} :
    ∀ p ∈ spatialPoints L, |p.proj 2| ≤ 2 := by
  rintro _ ⟨q, -, rfl⟩
  show |collarPlane q.proj 2| ≤ 2
  rw [collarPlane, pictureMap, pictureEquiv_apply]
  have h := collarHeight_mem q.proj.2.2
  simp only [Matrix.cons_val, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- A link beside the closure of two states. -/
theorem exists_link_spatialPoints
    (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (puncturedOpens points × openUnitInterval)) (i j : Fin 2) :
    ∃ L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      L'.support = spatialPoints L ∪ framedPoint '' closedState i j := by
  refine ⟨(L.map contMDiff_collarPlane injective_collarPlane
    isOrientationPreserving_collarPlane.injective_mfderiv).union (closureLink i j)
    (L.disjoint_image_map _ _ _ (disjoint_closureLink i j)), ?_⟩
  rw [FramedLink.support_union, FramedLink.support_map, support_closureLink, spatialPoints]

/-- The functional of a link is the matrix of its brackets with the closures. -/
theorem pictureFunctional_mk
    (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (puncturedOpens points × openUnitInterval)) :
    pictureFunctional A
        (SkeinAlgebra.mk (Manifold.planeOrientation.restrict (puncturedOpens points)) R A L) =
      closureBrackets A (spatialPoints L) := by
  ext i j
  rw [pictureFunctional_apply]
  refine (congrArg _ (SkeinModule.unionMap_mk ..)).trans (setBracket_eq A ?_).symm
  rw [FramedLink.support_union, FramedLink.support_map, support_closureLink, spatialPoints]

/-- **A half turn acts on the functional by the matrix of the half turn on the states.** -/
theorem stepMatrix_mul_pictureFunctional (b : Bool)
    (x : SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) R A) :
    stepMatrix A b * pictureFunctional A (skeinAction _ R A (restrictClass _ points
        (MappingClassGroup.mk _ _
          (halfTurn Manifold.planeOrientation (isTurnCentre_twistCentre b)))) x) =
      pictureFunctional A x * (stepMatrix A b)ᵀ := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, map_add, Matrix.mul_add, Matrix.add_mul, hx, hy]
  | hmk s L =>
    rw [map_smul, map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg (s • ·) ?_
    rw [restrictClass_mk, skeinAction_mk_apply, SkeinAlgebra.inducedMap_mk, pictureFunctional_mk,
      pictureFunctional_mk]
    have hc := isTurnCentre_twistCentre b
    have e : ∀ L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (puncturedOpens points × openUnitInterval),
        L'.support = tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ))
          (Prod.map (puncturedMap (halfTurn Manifold.planeOrientation hc)) id) '' L.support →
        spatialPoints L' = push (flatTurn (twistCentre b) (1 / 2)) '' spatialPoints L := by
      intro L' hL'
      have hd1 := contMDiff_collarPlane.mdifferentiable (n := ∞) (by simp)
      have hd2 := (Skein.contMDiff_thicken
        (contMDiff_puncturedMap (halfTurn Manifold.planeOrientation hc))).mdifferentiable
          (n := ∞) (by simp)
      have hd3 := ((flatTurn (twistCentre b) (1 / 2)).contDiff_toFun 1).contMDiff.mdifferentiable
        (n := ∞) (by simp)
      rw [spatialPoints, spatialPoints, hL', image_image, image_image]
      refine image_congr fun p _ => ?_
      show (tangentMap _ _ collarPlane ∘ tangentMap _ _ _) p =
        (tangentMap _ _ ((flatTurn (twistCentre b) (1 / 2)).toFun 1) ∘
          tangentMap _ _ collarPlane) p
      rw [← tangentMap_comp hd1 hd2, ← tangentMap_comp hd3 hd1, flatTurn_comp_collarPlane hc]
    refine (congrArg (fun X => stepMatrix A b * closureBrackets A X)
      (e _ (FramedLink.support_map ..))).trans ?_
    exact stepMatrix_mul_closureBrackets A b abs_height_spatialPoints
      (exists_link_spatialPoints L) fun i j => by
        rw [← e _ (FramedLink.support_map L (Skein.contMDiff_thicken
          (contMDiff_puncturedMap (halfTurn Manifold.planeOrientation hc)))
          ((injective_puncturedMap _).prodMap Function.injective_id)
          (isOrientationPreserving_thicken (contMDiff_puncturedMap _)
            (isOrientationPreserving_puncturedMap _)).injective_mfderiv)]
        exact exists_link_spatialPoints _ i j

variable {A : ℂˣ} {r : ℕ}

/-- **The twists act by the monodromy in one basis**, up to scalars, times matrices on the
right. -/
theorem exists_pictureFunctional_twist (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) :
    ∃ (D : GL (Fin 2) ℂ) (u : Bool → ℂˣ) (Q : Bool → Matrix (Fin 2) (Fin 2) ℂ), ∀ b x,
      pictureFunctional A (skeinAction _ ℂ A
          (restrictClass _ points (twistHom Manifold.planeOrientation (.of b))) x) =
        ((u b : ℂ) • ((D : Matrix (Fin 2) (Fin 2) ℂ) *
          (TwistMonodromy.monodromy (A⁻¹ ^ 4) (.of b) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((D⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))) * pictureFunctional A x * Q b := by
  obtain ⟨D, hD⟩ := exists_inv_stepMatrix_sq_eq hA hr
  refine ⟨D, fun _ => A ^ 2, fun b => (stepMatrix A b)ᵀ ^ 2, fun b x => ?_⟩
  rw [Units.val_pow_eq_pow_val, ← hD b, twistHom_eq_halfTurn_sq, map_pow, map_pow, sq, sq,
    AlgEquiv.mul_apply]
  have hinv : (stepMatrix A b)⁻¹ * stepMatrix A b = 1 := by
    rw [inv_stepMatrix]
    simpa using stepMatrix_mul_inv A⁻¹ b
  have step : ∀ y, pictureFunctional A (skeinAction _ ℂ A (restrictClass _ points
      (MappingClassGroup.mk _ _
        (halfTurn Manifold.planeOrientation (isTurnCentre_twistCentre b)))) y) =
      (stepMatrix A b)⁻¹ * (pictureFunctional A y * (stepMatrix A b)ᵀ) := fun y => by
    rw [← stepMatrix_mul_pictureFunctional, ← mul_assoc, hinv, one_mul]
  rw [step, step]
  simp only [sq, mul_assoc]

end Canon.FourPuncturedSphere

end
