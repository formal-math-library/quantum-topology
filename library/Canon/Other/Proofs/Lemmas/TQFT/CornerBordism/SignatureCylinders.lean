import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalCylinder
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureReparam
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHorizontal

/-!
# Composites of cylinders with signature zero

Composites of mapping cylinders that match the Lagrangians carry signature zero, so they are
determined by the underlying bordisms with corners.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

variable {X Y Z : ClosedOrientedManifold 1} {A B C : SignatureBordism X Y}

/-- Between bordisms with all signatures zero, equivalence is that of bordisms with corners. -/
theorem isEquivalent_of_signature_eq_zero {M M' : SignatureCornerBordism A B}
    (h : CornerBordism.IsEquivalent M.bordism M'.bordism) (z : ∀ c, M.signature c = 0)
    (z' : ∀ c, M'.signature c = 0) : IsEquivalent M M' :=
  h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun _ ↦ (z' _).trans (z _).symm⟩

theorem matchesLagrangians_refl (A : SignatureBordism X Y) :
    MatchesLagrangians A A (Bordism.Iso.refl A.bordism) := fun v ↦ by
  rw [show (Bordism.Iso.refl A.bordism).interiorMap v = v from
    Subtype.ext (RealFirstCohomology.map_id_apply _)]

theorem MatchesLagrangians.trans {φ : Bordism.Iso A.bordism B.bordism}
    {ψ : Bordism.Iso B.bordism C.bordism} (hφ : MatchesLagrangians A B φ)
    (hψ : MatchesLagrangians B C ψ) : MatchesLagrangians A C (φ.trans ψ) := fun v ↦ by
  have e : (φ.trans ψ).interiorMap v = φ.interiorMap (ψ.interiorMap v) := Subtype.ext <| by
    show RealFirstCohomology.map _ v.1 = RealFirstCohomology.map _ (RealFirstCohomology.map _ v.1)
    rw [RealFirstCohomology.map_map]
    rfl
  rw [e, hφ, hψ]

/-- Mapping cylinders with signature zero compose to that of the composite diffeomorphism. -/
theorem cylinder_vcomp_cylinder {φ : Bordism.Iso A.bordism B.bordism}
    (hφ : MatchesLagrangians A B φ) (ψ : Bordism.Iso B.bordism C.bordism) :
    IsEquivalent ((cylinder φ).vcomp (cylinder ψ)) (cylinder (φ.trans ψ)) :=
  (cylinder_vcomp hφ (cylinder ψ)).trans <| isEquivalent_of_signature_eq_zero
    ((CornerBordism.mappingCylinder_vcomp φ _).symm.trans
      (CornerBordism.mappingCylinder_trans φ ψ))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- A horizontal composite of bordisms with all signatures zero has all signatures zero. -/
theorem signature_hcomp_eq_zero {A A' : SignatureBordism X Y} {B B' : SignatureBordism Y Z}
    {M : SignatureCornerBordism A A'} {N : SignatureCornerBordism B B'}
    (z : ∀ c, M.signature c = 0) (z' : ∀ c, N.signature c = 0)
    (c : ConnectedComponents (M.bordism.hcomp N.bordism).carrier) :
    (M.hcomp N).signature c = 0 := by
  simp [hcomp, z, z']

theorem cylinder_hcomp_cylinder {A A' : SignatureBordism X Y} {B B' : SignatureBordism Y Z}
    (φ : Bordism.Iso A.bordism A'.bordism) (ψ : Bordism.Iso B.bordism B'.bordism) :
    IsEquivalent ((cylinder φ).hcomp (cylinder ψ))
      (cylinder (A := A.comp B) (B := A'.comp B') (φ.comp ψ)) :=
  isEquivalent_of_signature_eq_zero (CornerBordism.mappingCylinder_hcomp φ ψ)
    (signature_hcomp_eq_zero (fun _ ↦ rfl) fun _ ↦ rfl) fun _ ↦ rfl

theorem idCylinder_hcomp_idCylinder (A : SignatureBordism X Y) (B : SignatureBordism Y Z) :
    IsEquivalent ((idCylinder A).hcomp (idCylinder B)) (idCylinder (A.comp B)) :=
  isEquivalent_of_signature_eq_zero (CornerBordism.refl_hcomp_refl A.bordism B.bordism)
    (signature_hcomp_eq_zero (fun _ ↦ rfl) fun _ ↦ rfl) fun _ ↦ rfl

end Canon.SignatureCornerBordism

end
