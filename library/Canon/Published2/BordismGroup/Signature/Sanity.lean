import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Published2.BordismGroup.Signature

/-!
# Tests for the signature homomorphism

* The value on the class of a manifold is its signature.
* The complex projective plane has the value `1`, so the homomorphism is surjective.
* It vanishes on the manifolds that bound, and changes sign with the orientation.
-/

noncomputable section

namespace Published2.BordismGroup.SignatureSanity

open BordismB

/-- The value on the class of a manifold is the signature of the manifold. -/
theorem signature_mk (M : ClosedOrientedManifold 4) :
    signature (BordismB.BordismGroup.mk M) = Manifold.signature 1 M.orientation :=
  BordismB.BordismGroup.lift_mk _ _ _ M

/-- The complex projective plane has signature one. -/
theorem signature_projectivePlane :
    signature (BordismB.BordismGroup.mk
      ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩) = 1 :=
  (signature_mk _).trans (BordismPresentation.Signature.eq_signature _
    Kirby.ProjectivePlane.isSignature_orientation).symm

/-- Every integer is the signature of a class. -/
theorem surjective_signature : Function.Surjective signature := fun n =>
  ⟨n • BordismB.BordismGroup.mk ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩, by
    rw [map_zsmul, signature_projectivePlane, smul_eq_mul, mul_one]⟩

/-- A manifold with the opposite orientation has the opposite signature. -/
theorem signature_mk_reverse (M : ClosedOrientedManifold 4) :
    signature (BordismB.BordismGroup.mk M.reverse) = -signature (BordismB.BordismGroup.mk M) := by
  rw [BordismB.BordismGroup.mk_reverse, map_neg]

/-- Cobordant manifolds have the same signature. -/
theorem signature_eq_of_bordism {M N : ClosedOrientedManifold 4} (W : BordismB M N) :
    Manifold.signature 1 M.orientation = Manifold.signature 1 N.orientation := by
  rw [← signature_mk, ← signature_mk, (BordismB.BordismGroup.mk_eq_mk_iff).2 ⟨W⟩]

/-- The projective plane does not bound. -/
theorem isEmpty_bordism_projectivePlane :
    IsEmpty (BordismB (ClosedOrientedManifold.empty 4)
      ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩) := by
  refine ⟨fun W => ?_⟩
  have h := congrArg signature ((BordismB.BordismGroup.mk_eq_mk_iff).2 ⟨W⟩)
  rw [BordismB.BordismGroup.mk_empty, map_zero, signature_projectivePlane] at h
  exact zero_ne_one h

end Published2.BordismGroup.SignatureSanity

end
