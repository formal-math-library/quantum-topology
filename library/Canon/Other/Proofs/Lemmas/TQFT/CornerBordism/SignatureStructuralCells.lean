import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureSymmetricMonoidalData

/-!
# The constraints of disjoint union with signatures are structural

Tensor products of structural 2-morphisms, the tensorators, the squares and the coherence cells
of disjoint union are classes with signature zero of diffeomorphisms.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignatureBordismBicategory.IsStructural

open Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData SignatureBordism
  SignatureCornerBordism

variable {A A' A'' B B' B'' : SignatureBordismBicategory}

instance tensorHom₂ {f f₁ : A ⟶ A'} {g g₁ : B ⟶ B'} (η : f ⟶ f₁) (θ : g ⟶ g₁)
    [hη : IsStructural η] [hθ : IsStructural θ] :
    IsStructural (SymmetricMonoidalBicategoryData.tensorHom₂ η θ) := by
  obtain ⟨φ, h, rfl⟩ := hη.exists_eq
  obtain ⟨ψ, h', rfl⟩ := hθ.exists_eq
  exact ⟨_, h.sum h', sumHom_isoOfDiffeomorph h h'⟩

instance tensorIso {f f₁ : A ⟶ A'} {g g₁ : B ⟶ B'} (η : f ≅ f₁) (θ : g ≅ g₁)
    [IsStructural η.hom] [IsStructural θ.hom] :
    IsStructural (SymmetricMonoidalBicategoryData.tensorIso η θ).hom :=
  tensorHom₂ η.hom θ.hom

instance tensorId (A B : SignatureBordismBicategory) :
    IsStructural (SymmetricMonoidalBicategoryData.tensorId A B).hom :=
  isStructural_sumIdIso A B

instance tensorComp (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    IsStructural (SymmetricMonoidalBicategoryData.tensorComp f g f' g').hom :=
  @IsStructural.inv _ _ _ _ _ (isStructural_sumCompIso f f' g g')

section Cylinders

variable (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier)
  (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)

instance cylinderCompIso (ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A''.manifold.carrier)
    (hψ : IsOrientationPreserving A'.manifold.orientation A''.manifold.orientation ψ) :
    IsStructural (SignatureBordismBicategory.cylinderCompIso φ hφ ψ hψ).hom :=
  isStructural_isoToCylinder (f := cylinderHom φ hφ ≫ cylinderHom ψ hψ) _

instance cylinderCongrIso {φ' : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier}
    (hφ' : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ')
    (h : ∀ x, φ x = φ' x) :
    IsStructural (SignatureBordismBicategory.cylinderCongrIso hφ hφ' h).hom :=
  isStructural_isoToCylinder (f := cylinderHom φ hφ) _

end Cylinders

variable (a b c e : SignatureBordismBicategory)

set_option backward.isDefEq.respectTransparency false in
theorem cylinderEquivalence_counit (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A'.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ) :
    IsStructural (cylinderEquivalence φ hφ).counit.hom :=
  IsStructural.adjointifyCounit _ _

set_option backward.isDefEq.respectTransparency false in
instance associator_unit : IsStructural (associator a b c).unit.hom := by
  change IsStructural (_ ≪≫ _ : _ ≅ _).hom
  infer_instance

instance associator_counit : IsStructural (associator a b c).counit.hom :=
  cylinderEquivalence_counit (associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a b c)

instance associatorNat {a' b' c' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') : IsStructural (SymmetricMonoidalBicategoryData.associatorNat f g h).hom := by
  change IsStructural (associatorSquare f g h).hom
  rw [associatorSquare]
  exact IsStructural.zeroIso _ _

instance leftUnitorNat {a' : SignatureBordismBicategory} (f : a ⟶ a') :
    IsStructural (SymmetricMonoidalBicategoryData.leftUnitorNat f).hom := by
  change IsStructural (leftUnitorSquare f).hom
  rw [leftUnitorSquare]
  exact IsStructural.zeroIso _ _

instance rightUnitorNat {a' : SignatureBordismBicategory} (f : a ⟶ a') :
    IsStructural (SymmetricMonoidalBicategoryData.rightUnitorNat f).hom := by
  change IsStructural (rightUnitorSquare f).hom
  rw [rightUnitorSquare]
  exact IsStructural.zeroIso _ _

instance braidingNat {a' b' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b') :
    IsStructural (SymmetricMonoidalBicategoryData.braidingNat f g).hom := by
  change IsStructural (exchangeSquare f g).hom
  rw [exchangeSquare]
  exact IsStructural.zeroIso _ _

instance pentagonator :
    IsStructural (SymmetricMonoidalBicategoryData.pentagonator a b c e).hom := by
  change IsStructural (pentagonatorIso a b c e).hom
  rw [pentagonatorIso]
  exact IsStructural.zeroIso _ _

instance middleUnit :
    IsStructural (SymmetricMonoidalBicategoryData.middleUnit a b).hom := by
  change IsStructural (middleUnitIso a b).hom
  rw [middleUnitIso]
  exact IsStructural.zeroIso _ _

instance leftUnit_cell :
    IsStructural (SymmetricMonoidalBicategoryData.leftUnit a b).hom := by
  change IsStructural (leftUnitIso a b).hom
  rw [leftUnitIso]
  exact IsStructural.zeroIso _ _

instance rightUnit_cell :
    IsStructural (SymmetricMonoidalBicategoryData.rightUnit a b).hom := by
  change IsStructural (rightUnitIso a b).hom
  rw [rightUnitIso]
  exact IsStructural.zeroIso _ _

instance hexagonatorForward :
    IsStructural (SymmetricMonoidalBicategoryData.hexagonatorForward a b c).hom := by
  change IsStructural (hexagonatorForwardIso a b c).hom
  rw [hexagonatorForwardIso]
  exact IsStructural.zeroIso _ _

instance hexagonatorReverse :
    IsStructural (SymmetricMonoidalBicategoryData.hexagonatorReverse a b c).hom := by
  change IsStructural (hexagonatorReverseIso a b c).hom
  rw [hexagonatorReverseIso]
  exact IsStructural.zeroIso _ _

instance syllepsis :
    IsStructural (SymmetricMonoidalBicategoryData.syllepsis a b).hom := by
  change IsStructural (syllepsisIso a b).hom
  rw [syllepsisIso]
  exact IsStructural.zeroIso _ _

end Canon.SignatureBordismBicategory.IsStructural

end
