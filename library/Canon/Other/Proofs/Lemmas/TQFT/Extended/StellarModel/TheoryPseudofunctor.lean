import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComposition
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomIdComp
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomModification
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomTransformation

/-!
# The pseudofunctor from stellar Frobenius algebras to theories

A stellar separable symmetric Frobenius algebra gives the evaluation in its model, a morphism a
transformation, a 2-morphism a modification. Identities and composites are respected up to the
modifications which are the identity at the point, so this is a pseudofunctor, and it is fully
faithful on 2-morphisms.
-/

universe u

namespace Canon.StellarFrobenius

open CategoryTheory Bicategory Alg2 Bord2 Bord2.Unoriented SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {X Y Z : StellarFrobenius k}

namespace Hom

/-- The transformation of an identity maps to the identity transformation by exactly one
modification that is the identity at the point. -/
theorem existsUnique_idModification (X : StellarFrobenius k) :
    ∃! μ : SymmetricMonoidalModification (Hom.id X).transformation
      (SymmetricMonoidalTransformation.id (evalHomomorphism X.model)),
      ∀ x, μ.app ⟨.of x⟩ = 𝟙 (𝟙 X.algebra) :=
  existsUnique_modificationToId (Hom.id X).isNaturalAtGenerators (fun _ => 𝟙 _) fun e => by
    have h : tensorHom₂ (𝟙 (𝟙 X.algebra)) (𝟙 (𝟙 X.algebra)) ≫
        (tensorId X.algebra X.algebra).hom = (tensorId X.algebra X.algebra).hom :=
      (congrArg (· ≫ _) (tensor.map₂_id _)).trans (Category.id_comp _)
    cases e with
    | ev =>
      refine Eq.mpr (congrArg (BicatSquare.IsNatural _ _ · _) h) ?_
      exact StellarHom.isNatural_evSquare_id X.stellar
    | coev =>
      refine Eq.mpr (congrArg (BicatSquare.IsNatural _ _ _ ·) h) ?_
      exact StellarHom.isNatural_coevSquare_id X.stellar

/-- The transformation of a composite maps to the composite of the transformations by exactly one
modification that is the identity at the point. -/
theorem existsUnique_compModification (f : Hom X Y) (g : Hom Y Z) :
    ∃! μ : SymmetricMonoidalModification (f.comp g).transformation
      (f.transformation.comp g.transformation),
      ∀ x, μ.app ⟨.of x⟩ = 𝟙 (f.context.hom ≫ g.context.hom) :=
  existsUnique_modificationToComp f.isNaturalAtGenerators g.isNaturalAtGenerators
    (f.comp g).isNaturalAtGenerators (fun _ => 𝟙 _) fun e => by
    have h : tensorHom₂ (𝟙 (f.context.hom ≫ g.context.hom)) (𝟙 (f.context.hom ≫ g.context.hom)) ≫
        (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).inv =
          (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).inv :=
      (congrArg (· ≫ _) (tensor.map₂_id _)).trans (Category.id_comp _)
    cases e with
    | ev =>
      refine Eq.mpr (congrArg (BicatSquare.IsNatural _ _ · _) h) ?_
      exact StellarHom.isNatural_evSquare_comp f.toStellarHom g.toStellarHom
    | coev =>
      refine Eq.mpr (congrArg (BicatSquare.IsNatural _ _ _ ·) h) ?_
      exact StellarHom.isNatural_coevSquare_comp f.toStellarHom g.toStellarHom

/-- The comparison of the transformation of an identity with the identity transformation. -/
noncomputable def transformationId (X : StellarFrobenius k) :
    (Hom.id X).transformation ≅
      SymmetricMonoidalTransformation.id (evalHomomorphism X.model) :=
  @asIso _ _ _ _ (existsUnique_idModification X).choose (isIso_of_generators _ fun x => by
    rw [(existsUnique_idModification X).choose_spec.1 x]; exact IsIso.id _)

/-- The comparison of the transformation of a composite with the composite. -/
noncomputable def transformationComp (f : Hom X Y) (g : Hom Y Z) :
    (f.comp g).transformation ≅ f.transformation.comp g.transformation :=
  @asIso _ _ _ _ (existsUnique_compModification f g).choose (isIso_of_generators _ fun x => by
    rw [(existsUnique_compModification f g).choose_spec.1 x]; exact IsIso.id _)

/-- The comparison at an identity is the identity at the point. -/
theorem transformationId_app_of (X : StellarFrobenius k) (x : Unoriented.presentation.Obj) :
    (transformationId X).hom.app ⟨.of x⟩ = 𝟙 (𝟙 X.algebra) :=
  (existsUnique_idModification X).choose_spec.1 x

/-- The comparison at a composite is the identity at the point. -/
theorem transformationComp_app_of (f : Hom X Y) (g : Hom Y Z)
    (x : Unoriented.presentation.Obj) :
    (transformationComp f g).hom.app ⟨.of x⟩ = 𝟙 (f.context.hom ≫ g.context.hom) :=
  (existsUnique_compModification f g).choose_spec.1 x

/-- The inverse comparison at a composite is the identity at the point. -/
theorem transformationComp_inv_app_of (f : Hom X Y) (g : Hom Y Z)
    (x : Unoriented.presentation.Obj) :
    (transformationComp f g).inv.app ⟨.of x⟩ = 𝟙 (f.context.hom ≫ g.context.hom) := by
  have h := congrArg (fun μ : SymmetricMonoidalModification _ _ => μ.app ⟨.of x⟩)
    (transformationComp f g).inv_hom_id
  exact (Category.comp_id _).symm.trans
    ((congrArg ((transformationComp f g).inv.app ⟨.of x⟩ ≫ ·)
      (transformationComp_app_of f g x).symm).trans h)


end Hom

open Hom

/-- Stellar separable symmetric Frobenius algebras as unoriented theories: the evaluations in
their models, the transformations of their morphisms and the modifications of their 2-morphisms. -/
noncomputable def theoryPseudofunctor (k : Type u) [CommRing k] :
    StellarFrobenius k ⥤ᵖ
      SymmetricMonoidalHomomorphism Unoriented.presentation.Free (Alg2 k) where
  obj X := evalHomomorphism X.model
  map f := f.transformation
  map₂ α := modification _ _ α
  map₂_id f := modification_id f.isNaturalAtGenerators
  map₂_comp α β := modification_comp _ _ _ α β
  mapId := transformationId
  mapComp := transformationComp
  map₂_whisker_left f g h η := modification_ext fun x => by
    refine (modification_app_of _ _ _ x).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (transformationComp_app_of f g x) (congrArg₂ (· ≫ ·)
      (congrArg (f.context.hom ◁ ·) (modification_app_of _ _ η x))
      (transformationComp_inv_app_of f h x))).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right {_ _ _ f g} η h := modification_ext fun x => by
    refine (modification_app_of _ _ _ x).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (transformationComp_app_of f h x) (congrArg₂ (· ≫ ·)
      (congrArg (· ▷ h.context.hom) (modification_app_of _ _ η x))
      (transformationComp_inv_app_of g h x))).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := modification_ext fun x => by
    refine (modification_app_of _ _ _ x).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (transformationComp_app_of (f.comp g) h x)
      (congrArg₂ (· ≫ ·) (congrArg (· ▷ h.context.hom) (transformationComp_app_of f g x))
        (congrArg ((α_ f.context.hom g.context.hom h.context.hom).hom ≫ ·)
          (congrArg₂ (· ≫ ·) (congrArg (f.context.hom ◁ ·) (transformationComp_inv_app_of g h x))
            (transformationComp_inv_app_of f (g.comp h) x))))).symm
    exact ((Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _)
      (congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (Bicategory.whiskerLeft_id _ _) rfl).trans
        (Category.id_comp _)))).trans ((Category.id_comp _).trans (Category.comp_id _)))).symm
  map₂_left_unitor {X Y} f := modification_ext fun x => by
    refine (modification_app_of _ _ _ x).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (transformationComp_app_of (Hom.id X) f x)
      (congrArg (· ≫ (λ_ f.context.hom).hom)
        (congrArg (· ▷ f.context.hom) (transformationId_app_of X x)))).symm
    exact ((Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) rfl).trans
      (Category.id_comp _))).symm
  map₂_right_unitor {X Y} f := modification_ext fun x => by
    refine (modification_app_of _ _ _ x).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (transformationComp_app_of f (Hom.id Y) x)
      (congrArg (· ≫ (ρ_ f.context.hom).hom)
        (congrArg (f.context.hom ◁ ·) (transformationId_app_of Y x)))).symm
    exact ((Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (Bicategory.whiskerLeft_id _ _)
      rfl).trans (Category.id_comp _))).symm

/-- The pseudofunctor to theories is full and faithful on 2-morphisms. -/
theorem theoryPseudofunctor_mapFunctor_full_faithful (X Y : StellarFrobenius k) :
    ((theoryPseudofunctor k).mapFunctor X Y).Full ∧
      ((theoryPseudofunctor k).mapFunctor X Y).Faithful :=
  ⟨⟨fun {f g} μ => (modification_bijective (f := f) (g := g) f.isNaturalAtGenerators
      g.isNaturalAtGenerators).2 μ⟩,
    ⟨fun {f g} _ _ h => (modification_bijective (f := f) (g := g) f.isNaturalAtGenerators
      g.isNaturalAtGenerators).1 h⟩⟩

end Canon.StellarFrobenius
