import Canon.Other.Proofs.TQFT.CornerBordism.SymmetricMonoidalData
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBicategory
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCylinder
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureTensor

/-!
# Cylinders of diffeomorphisms in the componentwise signature bordism bicategory

The cylinder of an orientation-preserving diffeomorphism, with its only Lagrangian, is a
1-morphism. Cylinders compose as diffeomorphisms do, up to classes with signature zero, so each
is an adjoint equivalence.

## Main definitions

* `Canon.SignatureBordismBicategory.cylinderHom φ hφ`, `cylinderCompIso`, `cylinderCongrIso`;
* `Canon.SignatureBordismBicategory.cylinderEquivalence φ hφ`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignatureBordismBicategory

open Bicategory CategoryTheory.Prod SignatureBordism SignatureCornerBordism

variable {A A' A'' B B' : SignatureBordismBicategory}

/-- The cylinder of an orientation-preserving diffeomorphism, as a 1-morphism. -/
abbrev cylinderHom (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ) : A ⟶ A' :=
  SignatureBordism.cylinder φ hφ

/-- A diffeomorphism onto the cylinder of a diffeomorphism, as an isomorphism: its class with
signature zero. -/
abbrev isoToCylinder {f : A ⟶ A'} {φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier}
    {hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ}
    (Φ : Bordism.Iso f.bordism (Bordism.cylinder φ hφ)) : f ≅ cylinderHom φ hφ :=
  isoOfDiffeomorph (A := f) (A' := cylinderHom φ hφ) Φ
    (matchesLagrangians_of_eq_zero _ (eq_zero_of_mem_interiorCohomology_cylinder φ hφ))

instance isStructural_isoToCylinder {f : A ⟶ A'}
    {φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier}
    {hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ}
    (Φ : Bordism.Iso f.bordism (Bordism.cylinder φ hφ)) : IsStructural (isoToCylinder Φ).hom :=
  ⟨_, _, rfl⟩

/-- The cylinders of two diffeomorphisms compose to the cylinder of the composite, up to a
canonical 2-morphism: the class with signature zero of the diffeomorphism that keeps the manifold
coordinate.


-/
abbrev cylinderCompIso (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)
    (ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A''.manifold.carrier)
    (hψ : IsOrientationPreserving A'.manifold.orientation A''.manifold.orientation ψ) :
    cylinderHom φ hφ ≫ cylinderHom ψ hψ ≅
      cylinderHom (φ.trans ψ) (IsOrientationPreserving.trans_diffeomorph hφ hψ) :=
  isoToCylinder (f := cylinderHom φ hφ ≫ cylinderHom ψ hψ)
    (Bordism.Iso.cylinderTrans φ hφ ψ hψ (IsOrientationPreserving.trans_diffeomorph hφ hψ))

/-- The cylinders of diffeomorphisms with the same values are isomorphic. -/
abbrev cylinderCongrIso {φ φ' : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier}
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)
    (hφ' : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ')
    (h : ∀ x, φ x = φ' x) : cylinderHom φ hφ ≅ cylinderHom φ' hφ' :=
  isoToCylinder (f := cylinderHom φ hφ) (Bordism.Iso.cylinderCongr hφ hφ' h)

/-- The cylinder of a diffeomorphism is an adjoint equivalence, with the cylinder of the inverse
diffeomorphism as chosen inverse.


-/
def cylinderEquivalence (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ) : A ≌ A' :=
  Equivalence.mkOfAdjointifyCounit
    (cylinderCongrIso (φ := Diffeomorph.refl (𝓡 1) A.manifold.carrier ∞)
        (φ' := φ.trans φ.symm) (isOrientationPreserving_id A.manifold.orientation)
        (IsOrientationPreserving.trans_diffeomorph hφ hφ.symm_diffeomorph)
        (fun x ↦ (φ.symm_apply_apply x).symm) ≪≫
      (cylinderCompIso φ hφ φ.symm hφ.symm_diffeomorph).symm)
    (cylinderCompIso φ.symm hφ.symm_diffeomorph φ hφ ≪≫
      cylinderCongrIso (φ' := Diffeomorph.refl (𝓡 1) A'.manifold.carrier ∞)
        (IsOrientationPreserving.trans_diffeomorph hφ.symm_diffeomorph hφ)
        (isOrientationPreserving_id A'.manifold.orientation) φ.apply_symm_apply)

end Canon.SignatureBordismBicategory

end
