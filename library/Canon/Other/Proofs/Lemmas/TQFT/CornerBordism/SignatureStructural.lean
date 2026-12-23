import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureTensorHom
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Structural classes with signatures

A 2-morphism of the componentwise signature bordism bicategory is structural if it is the class
with signature zero of a diffeomorphism that matches the Lagrangians. Structural 2-morphisms are
closed under the operations of the bicategory, and two of them are equal when their bordisms with
corners are equivalent. So equations between structural 2-morphisms are inherited from bordisms
with corners.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

namespace SignatureBordism

open SignatureCornerBordism

variable {X Y : ClosedOrientedManifold 1} {A B : SignatureBordism X Y}

/-- The class of bordisms with corners under a class with signatures. -/
def forgetHom (η : A ⟶ B) : A.bordism ⟶ B.bordism :=
  Quotient.map SignatureCornerBordism.bordism
    (fun _ _ (h : IsEquivalent _ _) ↦
      h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) η

end SignatureBordism

namespace SignatureBordismBicategory

open Bicategory SignatureBordism SignatureCornerBordism

variable {X Y Z U : SignatureBordismBicategory}

/-- A 2-morphism is structural if a diffeomorphism gives it with signature zero. -/
class IsStructural {f g : X ⟶ Y} (η : f ⟶ g) : Prop where
  exists_eq : ∃ φ h, η = (isoOfDiffeomorph (A := f) (A' := g) φ h).hom

namespace IsStructural

variable {f f₁ f₂ : X ⟶ Y} {g g₁ : Y ⟶ Z}

/-- Structural 2-morphisms over the same class of bordisms with corners are equal. -/
theorem eq {η θ : f ⟶ f₁} [hη : IsStructural η] [hθ : IsStructural θ]
    (e : forgetHom (A := f) (B := f₁) η = forgetHom (A := f) (B := f₁) θ) : η = θ := by
  obtain ⟨φ, h, rfl⟩ := hη.exists_eq
  obtain ⟨ψ, h', rfl⟩ := hθ.exists_eq
  exact isoOfDiffeomorph_eq_of e

/-- Structural isomorphisms over the same class of bordisms with corners are equal. -/
theorem iso_eq {η θ : f ≅ f₁} [IsStructural η.hom] [IsStructural θ.hom]
    (e : forgetHom (A := f) (B := f₁) η.hom = forgetHom (A := f) (B := f₁) θ.hom) : η = θ :=
  CategoryTheory.Iso.ext (IsStructural.eq e)

instance id (f : X ⟶ Y) : IsStructural (𝟙 f) :=
  ⟨_, matchesLagrangians_refl f, rfl⟩

instance comp (η : f ⟶ f₁) (θ : f₁ ⟶ f₂) [hη : IsStructural η] [hθ : IsStructural θ] :
    IsStructural (η ≫ θ) := by
  obtain ⟨φ, h, rfl⟩ := hη.exists_eq
  obtain ⟨ψ, h', rfl⟩ := hθ.exists_eq
  exact ⟨_, h.trans h', (isoOfDiffeomorph_trans h h').symm⟩

instance inv (e : f ≅ f₁) [he : IsStructural e.hom] : IsStructural e.inv := by
  obtain ⟨φ, h, e'⟩ := he.exists_eq
  obtain rfl : e = isoOfDiffeomorph φ h := CategoryTheory.Iso.ext e'
  exact ⟨φ.symm, h.symm, rfl⟩

instance iso_refl (f : X ⟶ Y) : IsStructural (CategoryTheory.Iso.refl f).hom :=
  id f

instance iso_symm (e : f ≅ f₁) [IsStructural e.hom] : IsStructural e.symm.hom :=
  inv e

instance iso_trans (e : f ≅ f₁) (e' : f₁ ≅ f₂) [IsStructural e.hom] [IsStructural e'.hom] :
    IsStructural (e ≪≫ e').hom :=
  comp e.hom e'.hom

theorem hcompHom (η : f ⟶ f₁) (θ : g ⟶ g₁) [hη : IsStructural η] [hθ : IsStructural θ] :
    IsStructural (f := f ≫ g) (g := f₁ ≫ g₁)
      (SignatureCornerBordism.hcompHom (A := f) (A' := f₁) (B := g) (B' := g₁) η θ) := by
  obtain ⟨φ, h, rfl⟩ := hη.exists_eq
  obtain ⟨ψ, h', rfl⟩ := hθ.exists_eq
  exact ⟨_, h.comp h', hcompHom_homMk_cylinder (h.comp h')⟩

instance whiskerLeft (f : X ⟶ Y) (η : g ⟶ g₁) [IsStructural η] : IsStructural (f ◁ η) :=
  hcompHom (𝟙 f) η

instance whiskerRight (η : f ⟶ f₁) (g : Y ⟶ Z) [IsStructural η] : IsStructural (η ▷ g) :=
  hcompHom η (𝟙 g)

instance whiskerLeftIso (f : X ⟶ Y) (e : g ≅ g₁) [IsStructural e.hom] :
    IsStructural (Bicategory.whiskerLeftIso f e).hom :=
  whiskerLeft f e.hom

instance whiskerRightIso (e : f ≅ f₁) (g : Y ⟶ Z) [IsStructural e.hom] :
    IsStructural (Bicategory.whiskerRightIso e g).hom :=
  whiskerRight e.hom g

instance assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ U) : IsStructural (α_ f g h).hom :=
  ⟨_, matchesLagrangians_assoc f g h, rfl⟩

instance leftUnit (f : X ⟶ Y) : IsStructural (λ_ f).hom :=
  ⟨_, matchesLagrangians_leftUnit f, rfl⟩

instance rightUnit (f : X ⟶ Y) : IsStructural (ρ_ f).hom :=
  ⟨_, matchesLagrangians_rightUnit f, rfl⟩

/-! ### Coherence cells of the bicategory -/

instance bicategoricalComp {f₃ : X ⟶ Y} [BicategoricalCoherence f₁ f₂]
    [IsStructural (BicategoricalCoherence.iso (f := f₁) (g := f₂)).hom] (η : f ⟶ f₁) (θ : f₂ ⟶ f₃)
    [IsStructural η] [IsStructural θ] : IsStructural (η ⊗≫ θ) :=
  comp η _

instance bicategoricalIsoComp {f₃ : X ⟶ Y} [BicategoricalCoherence f₁ f₂]
    [IsStructural (BicategoricalCoherence.iso (f := f₁) (g := f₂)).hom] (η : f ≅ f₁)
    (θ : f₂ ≅ f₃) [IsStructural η.hom] [IsStructural θ.hom] : IsStructural (η ≪⊗≫ θ).hom :=
  iso_trans η _

instance coherence_refl (f : X ⟶ Y) : IsStructural (BicategoricalCoherence.refl f).iso.hom :=
  iso_refl f

instance coherence_whiskerLeft (f : X ⟶ Y) [BicategoricalCoherence g g₁]
    [IsStructural (BicategoricalCoherence.iso (f := g) (g := g₁)).hom] :
    IsStructural (BicategoricalCoherence.whiskerLeft f g g₁).iso.hom :=
  whiskerLeftIso f _

instance coherence_whiskerRight (g : Y ⟶ Z) [BicategoricalCoherence f f₁]
    [IsStructural (BicategoricalCoherence.iso (f := f) (g := f₁)).hom] :
    IsStructural (BicategoricalCoherence.whiskerRight f f₁ g).iso.hom :=
  whiskerRightIso _ g

instance coherence_tensorRight (f : X ⟶ Y) (u : Y ⟶ Y) [BicategoricalCoherence (𝟙 Y) u]
    [IsStructural (BicategoricalCoherence.iso (f := 𝟙 Y) (g := u)).hom] :
    IsStructural (BicategoricalCoherence.tensorRight f u).iso.hom :=
  iso_trans (ρ_ f).symm _

instance coherence_tensorRight' (f : X ⟶ Y) (u : Y ⟶ Y) [BicategoricalCoherence u (𝟙 Y)]
    [IsStructural (BicategoricalCoherence.iso (f := u) (g := 𝟙 Y)).hom] :
    IsStructural (BicategoricalCoherence.tensorRight' f u).iso.hom :=
  iso_trans _ (ρ_ f)

section

variable [BicategoricalCoherence f f₁]
  [IsStructural (BicategoricalCoherence.iso (f := f) (g := f₁)).hom]

instance coherence_left : IsStructural (BicategoricalCoherence.left f f₁).iso.hom :=
  iso_trans (λ_ f) _

instance coherence_left' : IsStructural (BicategoricalCoherence.left' f f₁).iso.hom :=
  iso_trans _ (λ_ f₁).symm

instance coherence_right : IsStructural (BicategoricalCoherence.right f f₁).iso.hom :=
  iso_trans (ρ_ f) _

instance coherence_right' : IsStructural (BicategoricalCoherence.right' f f₁).iso.hom :=
  iso_trans _ (ρ_ f₁).symm

end

instance coherence_assoc (h : Z ⟶ U) {i : X ⟶ U} [BicategoricalCoherence (f ≫ g ≫ h) i]
    [IsStructural (BicategoricalCoherence.iso (f := f ≫ g ≫ h) (g := i)).hom] :
    IsStructural (BicategoricalCoherence.assoc f g h i).iso.hom :=
  iso_trans (α_ f g h) _

instance coherence_assoc' (h : Z ⟶ U) {i : X ⟶ U} [BicategoricalCoherence i (f ≫ g ≫ h)]
    [IsStructural (BicategoricalCoherence.iso (f := i) (g := f ≫ g ≫ h)).hom] :
    IsStructural (BicategoricalCoherence.assoc' f g h i).iso.hom :=
  iso_trans _ (α_ f g h).symm

instance adjointifyCounit {g' : Y ⟶ X} (η : 𝟙 X ≅ f ≫ g') (ε : g' ≫ f ≅ 𝟙 Y)
    [IsStructural η.hom] [IsStructural ε.hom] :
    IsStructural (Bicategory.adjointifyCounit η ε).hom := by
  unfold Bicategory.adjointifyCounit Bicategory.rightZigzagIso
  infer_instance

end IsStructural

end SignatureBordismBicategory

end Canon

end
