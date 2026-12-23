import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ClosedCircle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ClosedExample

/-!
# The great circle as a closed decorated manifold

A great circle of the three-sphere coloured by a projective module, with the class that takes the
degree of the colour on a turn, is a closed decorated cobordism, and a coloured triple.

## Main definitions

* `Canon.ClosedGreatCircle.cobordism`, `Canon.ClosedGreatCircle.triple`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ClosedGreatCircle

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The great circle coloured by `U`, with the class taking the value `g` on one turn. -/
def triple (U : UnrolledWeightModule r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ColouredTriple r where
  manifold := GreatCircle.sphereManifold
  graph := GreatCircle.graph _ U
  isClosed := rfl
  omega := (GreatCircle.circleClass g).comp (singularHomologyMap 1 (GreatCircle.angle U))

/-- The empty surface has no base points. -/
lemma basePoints_eq (U : UnrolledWeightModule r) :
    (Subtype.val ⁻¹' (ClosedGreatCircle.bordism.inFace '' range
      (DecoratedSurface.empty r).basePoint ∪
      ClosedGreatCircle.bordism.outFace '' range (DecoratedSurface.empty r).basePoint) :
        Set ↥(ClosedGreatCircle.graph (CouponColour (UnrolledWeightModule r)) U).imageᶜ) = ∅ := by
  simp [DecoratedSurface.empty]

lemma exists_class (U : UnrolledWeightModule r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ u : RelativeCohomologyOne
        ↥(ClosedGreatCircle.graph (CouponColour (UnrolledWeightModule r)) U).imageᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (ClosedGreatCircle.bordism.inFace '' range
          (DecoratedSurface.empty r).basePoint ∪
          ClosedGreatCircle.bordism.outFace '' range (DecoratedSurface.empty r).basePoint)),
      RelativeCohomologyOne.toHomologyHom u =
        (GreatCircle.circleClass g).comp (singularHomologyMap 1
          ((GreatCircle.angle U).comp (ClosedGreatCircle.pull U))) := by
  rw [basePoints_eq]
  exact RelativeCohomologyOne.bijective_toHomologyHom_empty.2 _

lemma class_value (U : UnrolledWeightModule r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {γ : C(Circle, ↥(ClosedGreatCircle.graph (CouponColour (UnrolledWeightModule r)) U).imageᶜ)}
    (h : IsMeridianLoop ClosedGreatCircle.bordism.orientation
      (ClosedGreatCircle.graph (CouponColour (UnrolledWeightModule r)) U).image
      ((ClosedGreatCircle.graph (CouponColour (UnrolledWeightModule r)) U).curve
        (Sum.inl (0 : Fin 1)))
      univ γ) :
    RelativeCohomologyOne.toHomologyHom (exists_class U g).choose (loopHomologyClass γ) =
      g := by
  refine (DFunLike.congr_fun (exists_class U g).choose_spec _).trans ?_
  show GreatCircle.circleClass g (singularHomologyMap 1
    ((GreatCircle.angle U).comp (ClosedGreatCircle.pull U)) (loopHomologyClass γ)) = g
  rw [singularHomologyMap_loopHomologyClass, ContinuousMap.comp_assoc,
    ← singularHomologyMap_loopHomologyClass, GreatCircle.class_angle_meridian
      (ClosedGreatCircle.isMeridianLoop_pull h), GreatCircle.circleClass_turn]

/-- A great circle of the sphere coloured by a projective module of degree `g`, as a closed
decorated manifold of weight `w`. -/
@[reducible]
def cobordism (U : UnrolledWeightModule r) {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hU : weightDegree g U) (hP : Projective U) (w : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) where
  bordism := ClosedGreatCircle.bordism
  weight := w
  graph := ClosedGreatCircle.graph _ U
  endEquiv := Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0)
  isMarkedEnd i := i.elim0
  image_inter_boundary := by
    have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstanceAs (IsEmpty Empty)
    have hb : (collarModel 2).boundary ClosedGreatCircle.bordism.carrier = ∅ := by
      rw [← ClosedGreatCircle.toBordism.image_boundary (by simp),
        ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]
    rw [hb, inter_empty]
    simp [eq_empty_of_isEmpty]
  omega := (exists_class U g).choose
  omega_inFace f h _ := DecoratedCobordism.ClosedExample.eq_of_empty _ _
  omega_outFace f h _ := DecoratedCobordism.ClosedExample.eq_of_empty _ _
  omega_meridian e γ hγ := by
    rcases e with e | e
    · obtain rfl : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg (weightDegree · U) (class_value U g hγ)).mpr hU
    · exact e.elim0
  admissible x _ := by
    refine Or.inl ⟨Sum.inl (0 : Fin 1), hP, ?_⟩
    have hs : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    have : ConnectedSpace GreatCircle.sphereManifold.carrier :=
      inferInstanceAs (ConnectedSpace SphereThree)
    have := ClosedManifold.preconnectedSpace GreatCircle.sphereManifold
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

end Canon.ClosedGreatCircle

end
