/-
The canonical tensor functor to the equivariantization of a de-equivariantization.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.Published5.FreeEquivariantTensor
import Canon.TensorCat.Equivariantization.Basic

/-!
# Free modules as equivariant objects of the de-equivariantization

Let `D` be a monoidal category over the representations of a finite group `G`, by a central functor
`Φ`, and let `A` be the algebra of functions on `G` in `D`. The group acts on the category `D_G` of
`A`-modules by right translation of the functions. Right translation also makes every free module
`A ⊗ X` an equivariant object, and this gives the canonical tensor functor from `D` to the
equivariantization of `D_G`.

## Main definitions

* `Published5.freeEquivariant Φ`: the tensor functor `X ↦ A ⊗ X` from `D` to the equivariant objects
  of `D_G`.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (Φ : CentralFunctor (Rep.FinDim k G) D)

/-- The isomorphism from the translate by `g` of the free module `A ⊗ X` to this module: right
translation of the functions by `g`. -/
def freeShift (X : D) (g : G) :
    (Φ.translationFunctor g).obj ((freeOver Φ).obj X) ≅ (freeOver Φ).obj X :=
  modIsoMk (M := (Φ.translationFunctor g).obj ((freeOver Φ).obj X)) (N := (freeOver Φ).obj X)
    (whiskerRightIso (regularTranslationAut Φ g) X)
    (smul_whiskerRight_aut (regularTranslationAut Φ g) X)

variable [IsIdempotentComplete D]

/-- The functor from `D` to the equivariant objects of its de-equivariantization that sends `X` to
the free module `A ⊗ X`. -/
def freeEquivariantFunctor : D ⥤ Equivariant Φ.deEquivAction where
  obj X :=
    { obj := (freeOver Φ).obj X
      u := freeShift Φ X
      comm := fun g h => Mod.hom_ext _ _
        (((comp_whiskerRight _ _ X).symm.trans
          (congrArg (· ▷ X) (regularTranslationAut_comp Φ g h))).trans (Category.id_comp _).symm) }
  map f := ⟨(freeOver Φ).map f, fun _ => Mod.hom_ext _ _ (whisker_exchange _ _)⟩
  map_id X := Equivariant.hom_ext ((freeOver Φ).map_id X)
  map_comp f g := Equivariant.hom_ext ((freeOver Φ).map_comp f g)

variable {Φ} in
/-- An isomorphism from the tensor product over `A` of two free modules that comes from their
product is a morphism of equivariant objects. -/
theorem isHom_of_μ_comp {X Y : D} {f : (freeOver Φ).obj X ⊗ (freeOver Φ).obj Y ≅
      (freeOver Φ).obj (X ⊗ Y)}
    (hf : μ (Mod.forget Φ.regularAlgebra.X) _ _ ≫ f.hom.hom = freeProduct Φ X Y) :
    Equivariant.IsHom ((freeEquivariantFunctor Φ).obj X ⊗ (freeEquivariantFunctor Φ).obj Y)
      ((freeEquivariantFunctor Φ).obj (X ⊗ Y)) f.hom := fun g => by
  let := Φ.translationMonoidal g
  have h1 := (Φ.tensorCategory_spec.2.1 g).2 ((freeOver Φ).obj X) ((freeOver Φ).obj Y)
  have : IsSplitEpi (μ (Mod.forget Φ.regularAlgebra.X)
      ((Φ.translationFunctor g).obj ((freeOver Φ).obj X))
      ((Φ.translationFunctor g).obj ((freeOver Φ).obj Y))) :=
    isSplitEpi_of_comp_hom ((Mod.forget _).mapIso (μIso (Φ.translationFunctor g) _ _)) h1
      (@IsSplitEpi.id _ _ _ _ _ (isSplitEpi_μ_free f hf))
  have h2 := μ_natural (Mod.forget Φ.regularAlgebra.X) (freeShift Φ X g).hom (freeShift Φ Y g).hom
  have h3 := tensorHom_nuB (b := fun U => (Φ.regularBraiding U).inv)
    (whiskerLeft_regularTranslationAut Φ g X) Y
  change (Φ.translationFunctor g).map f.hom ≫ (freeShift Φ (X ⊗ Y) g).hom =
    (δ (Φ.translationFunctor g) ((freeOver Φ).obj X) ((freeOver Φ).obj Y) ≫
      ((freeShift Φ X g).hom ⊗ₘ (freeShift Φ Y g).hom)) ≫ f.hom
  rw [Category.assoc, ← cancel_epi (μ (Φ.translationFunctor g) _ _), μ_δ_assoc]
  refine Mod.hom_ext _ _ ((cancel_epi (μ (Mod.forget Φ.regularAlgebra.X)
      ((Φ.translationFunctor g).obj ((freeOver Φ).obj X))
      ((Φ.translationFunctor g).obj ((freeOver Φ).obj Y)))).1 ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (h3.symm.trans ?_))
  refine (congrArg (_ ≫ ·) hf.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h2).trans (Category.assoc _ _ _)

/-- The free module on `X ⊗ Y` is the tensor product over `A` of the free modules on `X` and `Y`, by
an isomorphism of equivariant modules under which the projection becomes the product. -/
theorem exists_freeTensorIso (X Y : D) :
    ∃ f : (freeEquivariantFunctor Φ).obj X ⊗ (freeEquivariantFunctor Φ).obj Y ≅
        (freeEquivariantFunctor Φ).obj (X ⊗ Y),
      μ (Mod.forget Φ.regularAlgebra.X) ((freeOver Φ).obj X) ((freeOver Φ).obj Y) ≫ f.hom.1.hom =
        freeProduct Φ X Y := by
  obtain ⟨f, hf, -⟩ := existsUnique_iso_of_isSplitCoequalizer (P := (freeOver Φ).obj (X ⊗ Y))
    (freeProductIsSplitCoequalizer Φ X Y) (FreeFactsBare.smul_nuB _ _ X Y)
  exact ⟨Equivariant.isoMk f (isHom_of_μ_comp hf), hf⟩

/-- The unit object is the free module on the unit object, by an isomorphism of equivariant modules
that takes the unit of `A` to the unit of `A`. -/
theorem exists_freeUnitIso :
    ∃ f : 𝟙_ (Equivariant Φ.deEquivAction) ≅ (freeEquivariantFunctor Φ).obj (𝟙_ D),
      ε (Mod.forget (D := D) Φ.regularAlgebra.X) ≫ f.hom.1.hom =
        (λ_ (𝟙_ D)).inv ≫ MonObj.one ▷ 𝟙_ D := by
  obtain ⟨u, hu⟩ := Φ.tensorCategory_spec.1.1
  let f : 𝟙_ (Mod D Φ.regularAlgebra.X) ≅ (freeOver Φ).obj (𝟙_ D) :=
    u.symm ≪≫ modIsoMk (M := Mod.regular Φ.regularAlgebra.X) (N := (freeOver Φ).obj (𝟙_ D))
      (ρ_ _).symm (show MonObj.mul ≫ (ρ_ Φ.regularAlgebra.X).inv = Φ.regularAlgebra.X ◁
        (ρ_ Φ.regularAlgebra.X).inv ≫ (α_ _ _ _).inv ≫ MonObj.mul ▷ 𝟙_ D by simp)
  have hf : ε (Mod.forget (D := D) Φ.regularAlgebra.X) ≫ f.hom.hom =
      (λ_ (𝟙_ D)).inv ≫ MonObj.one ▷ 𝟙_ D := by
    rw [unitors_inv_equal]
    exact (congrArg (· ≫ _) hu).trans ((comp_hom_comp_inv_comp ((Mod.forget _).mapIso u)
      (MonObj.one (X := Φ.regularAlgebra.X)) _).trans (rightUnitor_inv_naturality _))
  refine ⟨Equivariant.isoMk f fun g => ?_, hf⟩
  let := Φ.translationMonoidal g
  change (Φ.translationFunctor g).map f.hom ≫ (freeShift Φ (𝟙_ D) g).hom =
    η (Φ.translationFunctor g) ≫ f.hom
  rw [← cancel_epi (ε (Φ.translationFunctor g)), ε_η_assoc]
  refine modUnit_hom_ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Φ.tensorCategory_spec.2.1 g).1).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (Eq.trans ?_ hf.symm))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).symm.trans ?_))
  exact congrArg (· ▷ 𝟙_ D) (IsMonHom.one_hom (regularTranslationAut Φ g).hom)

/-- The projection from the tensor product of two free modules to their tensor product over `A`, for
the functor that forgets the actions of `A` and `G`, is a split epimorphism. -/
theorem isSplitEpi_μ_forget (X Y : D) :
    IsSplitEpi (μ (Equivariant.forget Φ.deEquivAction ⋙ Mod.forget Φ.regularAlgebra.X)
      ((freeEquivariantFunctor Φ).obj X) ((freeEquivariantFunctor Φ).obj Y)) := by
  obtain ⟨t, ht⟩ := exists_freeTensorIso Φ X Y
  exact ⟨⟨_, (congrArg (_ ≫ ·) (Category.comp_id _)).trans (@IsSplitEpi.id _ _ _ _ _
    (isSplitEpi_μ_free ((Equivariant.forget _).mapIso t) ht))⟩⟩

/-- The functor from `D` to the equivariant modules has exactly one tensor structure for which the
projection from `(A ⊗ X) ⊗ (A ⊗ Y)` to the tensor product over `A`, followed by the structure
isomorphism, is the product `(a ⊗ x) ⊗ (b ⊗ y) ↦ a b ⊗ (x ⊗ y)`. -/
theorem existsUnique_freeMonoidal :
    ∃! _ : (freeEquivariantFunctor Φ).Monoidal, ∀ X Y : D,
      μ (Mod.forget Φ.regularAlgebra.X) ((freeOver Φ).obj X) ((freeOver Φ).obj Y) ≫
        (μ (freeEquivariantFunctor Φ) X Y).1.hom = freeProduct Φ X Y := by
  let U := Equivariant.forget Φ.deEquivAction ⋙ Mod.forget Φ.regularAlgebra.X
  let : (freeEquivariantFunctor Φ ⋙ U).LaxMonoidal := freeLaxMonoidal Φ
  have : (Mod.forget (D := D) Φ.regularAlgebra.X).Faithful := ⟨fun hf => Mod.hom_ext _ _ hf⟩
  have h (X Y : D) (f : (freeEquivariantFunctor Φ).obj X ⊗ (freeEquivariantFunctor Φ).obj Y ⟶
      (freeEquivariantFunctor Φ).obj (X ⊗ Y)) : μ U _ _ ≫ U.map f =
        μ (Mod.forget Φ.regularAlgebra.X) ((freeOver Φ).obj X) ((freeOver Φ).obj Y) ≫ f.1.hom :=
    congrArg (· ≫ _) (Category.comp_id _)
  refine (existsUnique_congr fun m => forall₂_congr fun X Y => by rw [← h]; rfl).1
    (existsUnique_monoidal (F := freeEquivariantFunctor Φ) (U := U)
      ((exists_freeUnitIso Φ).imp fun _ => (congrArg (· ≫ _) (Category.comp_id _)).trans)
      (fun X Y => ?_) (isSplitEpi_μ_forget Φ))
  obtain ⟨t, ht⟩ := exists_freeTensorIso Φ X Y
  exact ⟨t, (h X Y t.hom).trans ht⟩

/-- The canonical tensor functor from a monoidal category `D` over the representations of a finite
group `G` to the equivariantization of its de-equivariantization `D_G`.

It sends `X` to the free module `A ⊗ X` over the algebra `A` of functions on `G`, with the action of
`G` on `A` by right translation as equivariant structure: the isomorphism from the translate by `g`
of `A ⊗ X` to `A ⊗ X` takes a function `f` to the function `x ↦ f (x * g)` and leaves `X` alone.

The tensor product of the equivariant objects is that over `A`. The tensor structure
`(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)` multiplies the functions: it is the only one for which the
projection from `(A ⊗ X) ⊗ (A ⊗ Y)` becomes the map `(a ⊗ x) ⊗ (b ⊗ y) ↦ a b ⊗ (x ⊗ y)`.

See more: egno-tensor-categories p.267
See more: dgno-braided-fusion-i p.35
See more: dgno-braided-fusion-i p.42
Convention: modules are left modules, where the first source has right modules `X ⊗ A`; `D` is any idempotent complete monoidal category with a central functor from the representations, which need not be fully faithful. -/
def freeEquivariant : MonoidalFunctor D (Equivariant Φ.deEquivAction) where
  toFunctor := freeEquivariantFunctor Φ
  monoidal := (existsUnique_freeMonoidal Φ).choose

end Published5

end
