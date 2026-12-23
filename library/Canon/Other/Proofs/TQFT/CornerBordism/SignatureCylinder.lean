import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordismComp

/-!
# Cylinders of diffeomorphisms with componentwise signature structure

The cylinder of a diffeomorphism has no interior classes, so it carries exactly one componentwise
signature structure.

## Main definitions

* `Canon.SignatureBordism.cylinder φ hφ`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SignatureBordism

variable {X Y : ClosedOrientedManifold 1}

/-- The cylinder of a diffeomorphism has no non-zero interior class. -/
theorem eq_zero_of_mem_interiorCohomology_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (u : (Bordism.cylinder φ hφ).interiorCohomology) : u = 0 := by
  let g : C(X.carrier ⊕ X.carrier, X.carrier ⊕ Y.carrier) :=
    ⟨Sum.map _root_.id φ, continuous_id.sumMap φ.continuous⟩
  let v : RealFirstCohomology X.idCylinder.carrier := u.1
  have hv : v ∈ X.idCylinder.interiorCohomology := by
    refine Bordism.mem_interiorCohomology.2 ?_
    have e : X.idCylinder.boundaryInclusion = (Bordism.cylinder φ hφ).boundaryInclusion.comp g :=
      ContinuousMap.ext fun z ↦ by
        rcases z with x | x
        · rfl
        · exact congrArg (fun a ↦ Manifold.cylinderCollarTop X.carrier (a, 0))
            (φ.symm_apply_apply x).symm
    refine (congrArg (fun k ↦ RealFirstCohomology.map k v) e).trans ?_
    refine (RealFirstCohomology.map_map (Bordism.cylinder φ hφ).boundaryInclusion
        g u.1).symm.trans ?_
    exact (congrArg (RealFirstCohomology.map g) u.2).trans (map_zero _)
  exact Subtype.ext (congrArg Subtype.val (eq_zero_of_mem_interiorCohomology_idCylinder ⟨v, hv⟩) :)

/-- The cylinder of a diffeomorphism, with its only componentwise signature structure.


-/
def cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ) : SignatureBordism X Y where
  bordism := Bordism.cylinder φ hφ
  lagrangian := ⊤
  isLagrangian := by
    refine Submodule.ext fun u ↦ iff_of_true (fun v _ ↦ ?_) trivial
    rw [eq_zero_of_mem_interiorCohomology_cylinder φ hφ u]
    exact map_zero _
  le_split s _ u _ := by
    rw [eq_zero_of_mem_interiorCohomology_cylinder φ hφ u]
    exact zero_mem _

end Canon.SignatureBordism

end
