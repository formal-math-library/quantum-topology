/-
Tests of the cylinders of the oriented bordism category.
-/
import Canon.Bordism.Ends
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cospan
import Canon.Published2.Bordism.Cylinder

/-!
# Tests of the cylinders

The ends of the cylinders are at the heights `0` and `1`, the mapping cylinder of a composite is the
composite of the mapping cylinders, that of the identity is the cylinder and the identity morphism,
and the mapping cylinder of the exchange of two points is not the identity.
-/

namespace Published2.Bordism.CylinderSanity

open scoped Manifold ContDiff
open CategoryTheory Set Function BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The cylinder is the one with which the library builds the bordism category. -/
theorem cylinder_eq (M : ClosedOrientedManifold m) : cylinder M = BordismB.cylinder M :=
  rfl

/-- The mapping cylinder is the bordism attached to a diffeomorphism in the library. -/
theorem mappingCylinder_eq (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : mappingCylinder f hf = ofDiffeo f hf :=
  rfl

/-- **Value.** The incoming end of the cylinder is `{0} × M`. -/
theorem inEnd_cylinder (M : ClosedOrientedManifold m) (x : M.carrier) :
    cylinderDiffeomorph M ((cylinder M).inEnd x) = (⟨0, by simp⟩, x) :=
  cylinderDiffeomorph_inCollar_zero x

/-- **Value.** The outgoing end of the cylinder is `{1} × M`. -/
theorem outEnd_cylinder (M : ClosedOrientedManifold m) (x : M.carrier) :
    cylinderDiffeomorph M ((cylinder M).outEnd x) = (⟨1, by simp⟩, x) :=
  cylinderDiffeomorph_outCollar_zero x

/-- **Value.** The incoming end of the mapping cylinder of `f` is `{0} × M`. -/
theorem inEnd_mappingCylinder (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : M.carrier) :
    cylinderDiffeomorph M ((mappingCylinder f hf).inEnd x) = (⟨0, by simp⟩, x) :=
  cylinderDiffeomorph_inCollar_zero x

/-- **Value.** The outgoing end of the mapping cylinder of `f` is `{1} × M`, read through `f`. -/
theorem outEnd_mappingCylinder (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : M.carrier) :
    cylinderDiffeomorph M ((mappingCylinder f hf).outEnd (f x)) = (⟨1, by simp⟩, x) :=
  (cylinderDiffeomorph_ofDiffeo_outCollar_zero f hf (f x)).trans
    (congrArg (Prod.mk _) (f.symm_apply_apply x))

/-- **Property.** The cylinder represents the identity of the bordism category. -/
theorem mk_cylinder (M : ClosedOrientedManifold m) : Hom.mk (cylinder M) = 𝟙 M :=
  rfl

/-- **Property.** Gluing a cylinder to an end of a bordism does not change its class. -/
theorem glue_cylinder_equiv (W : BordismB M N) :
    (glue (cylinder M) W).Equiv W ∧ (glue W (cylinder N)).Equiv W :=
  ⟨Hom.mk_comp_mk_eq_mk_iff_equiv.1 (Hom.id_comp (Hom.mk W)),
    Hom.mk_comp_mk_eq_mk_iff_equiv.1 (Hom.comp_id (Hom.mk W))⟩

/-- **Property.** The mapping cylinder of the identity is the cylinder. -/
theorem mappingCylinder_refl
    (h : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 m) M.carrier ∞)) :
    mappingCylinder (Diffeomorph.refl (𝓡 m) M.carrier ∞) h = cylinder M :=
  rfl

/-- **Property.** The mapping cylinder of a composite is the composite of the mapping cylinders. -/
theorem mk_mappingCylinder_trans (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (h : M.orientation.Preserves P.orientation (f.trans g)) :
    Hom.mk (mappingCylinder (f.trans g) h) =
      (Hom.mk (mappingCylinder f hf)).comp (Hom.mk (mappingCylinder g hg)) :=
  (Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq f hf g hg h).symm

/-- **Example.** The mapping cylinder of the exchange of two points is not the identity of the two
points: it joins different points of the two ends. -/
theorem mk_mappingCylinder_sumComm_ne :
    Hom.mk (mappingCylinder (ClosedOrientedManifold.sumComm point point)
      (ClosedOrientedManifold.preserves_sumComm point point)) ≠ 𝟙 (point.sum point) := by
  intro h
  let f := ClosedOrientedManifold.sumComm point point
  have hf := ClosedOrientedManifold.preserves_sumComm point point
  let x : EuclideanSpace ℝ (Fin 0) := 0
  obtain ⟨e, hin, hout⟩ := (Hom.mk_eq_mk_iff.1 h.symm).exists_homeomorph
  have h1 := congrArg e.continuous.connectedComponentsMap
    (compOut_ofDiffeo (Diffeomorph.refl _ (point.sum point).carrier ∞)
      (Manifold.Orientation.Preserves.id _) (Sum.inl x))
  have h2 : (ofDiffeo f hf).compOut (ConnectedComponents.mk (f (Sum.inr x))) =
      (ofDiffeo f hf).compIn (ConnectedComponents.mk (Sum.inl x)) :=
    (congrArg ConnectedComponents.mk (hout (Sum.inl x))).symm.trans
      (h1.trans (congrArg ConnectedComponents.mk (hin (Sum.inl x))))
  have h3 := (bijective_compIn_ofDiffeo f hf).1 ((compOut_ofDiffeo f hf (Sum.inr x)).symm.trans h2)
  exact Sum.inr_ne_inl (congrArg (ConnectedComponents.equivSum point.carrier point.carrier) h3)

end Published2.Bordism.CylinderSanity
