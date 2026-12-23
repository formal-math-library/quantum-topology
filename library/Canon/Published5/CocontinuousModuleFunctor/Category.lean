/-
The category of cocontinuous module functors between module categories in the presentable
setting, after Brochier, Jordan and Snyder, On dualizability of braided tensor categories.
-/
import Canon.Lemmas.Published5.ModuleFunctorColimit
import Canon.Published5.CocontinuousModuleFunctor
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The category of cocontinuous module functors

Let `C`, `D` and `E` be tensor categories in the presentable setting, let `M` be a
`C`–`D`-bimodule category and `N` a `C`–`E`-bimodule category. The `C`-module functors from `M` to
`N` that are linear and preserve small colimits are the objects of a linear category `Fun_C(M, N)`,
whose morphisms are the module transformations.

## Main definitions

* `Published5.CocontinuousModuleFunctor.category`: the category `Fun_C(M, N)`.
* `Published5.CocontinuousModuleFunctor.natTrans`, `Published5.CocontinuousModuleFunctor.homMk`: the
  natural transformation underlying a morphism, and the morphism given by a module transformation.
* `Published5.CocontinuousModuleFunctor.forget M N`: the functor that forgets the isomorphisms
  `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`.

## Implementation notes

The natural transformations between two functors on a large category form a type in a larger
universe than the morphisms of that category. For functors that preserve small colimits on a
locally presentable category this type is small, and the morphisms of `Fun_C(M, N)` are the
elements of a small copy of the type of module transformations. In this way `Fun_C(M, N)` lives in
the same universes as `M` and `N`.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

namespace CocontinuousModuleFunctor

variable {M : BimodCatB C D} {N : BimodCatB C E}

/-- The module transformations between two cocontinuous module functors, as a linear subspace of
the natural transformations between the underlying functors. -/
def transformations (F G : CocontinuousModuleFunctor M N) :
    Submodule k (F.functor ⟶ G.functor) where
  carrier := {η | η.IsLeftModuleTransformation C.carrier}
  add_mem' {η θ} hη hθ c m := by
    have := (N.leftAction_bilinear.1 c).1
    have h : c ⊴ₗ (η.app m + θ.app m) = c ⊴ₗ η.app m + c ⊴ₗ θ.app m :=
      ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj c).map_add
    rw [NatTrans.app_add, NatTrans.app_add, h, Preadditive.comp_add, Preadditive.add_comp,
      hη c m, hθ c m]
  zero_mem' c m := by
    have := (N.leftAction_bilinear.1 c).1
    have h : c ⊴ₗ (0 : F.functor.obj m ⟶ G.functor.obj m) = 0 :=
      ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj c).map_zero _ _
    rw [NatTrans.app_zero, NatTrans.app_zero, h, comp_zero, zero_comp]
  smul_mem' r η hη c m := by
    have := (N.leftAction_bilinear.1 c).2.1
    have h : c ⊴ₗ (r • η.app m) = r • c ⊴ₗ η.app m :=
      ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj c).map_smul r _
    rw [NatTrans.app_smul, NatTrans.app_smul, h, Linear.comp_smul, Linear.smul_comp, hη c m]

/-- The identity of a module functor is a module transformation. -/
theorem id_mem_transformations (F : CocontinuousModuleFunctor M N) :
    𝟙 F.functor ∈ transformations F F := fun c m => by simp

/-- A composite of module transformations is a module transformation. -/
theorem comp_mem_transformations {F G H : CocontinuousModuleFunctor M N}
    {η : F.functor ⟶ G.functor} {θ : G.functor ⟶ H.functor} (hη : η ∈ transformations F G)
    (hθ : θ ∈ transformations G H) : η ≫ θ ∈ transformations F H := fun c m => by
  rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% (hη c m), hθ c m, Category.assoc]

/-- The module transformations between two cocontinuous module functors form a small type. -/
instance small_transformations (F G : CocontinuousModuleFunctor M N) :
    Small.{u} (transformations F G) :=
  have := M.isLocallyPresentable
  have := F.isCocontinuousLinear.2.2
  have := small_natTrans.{u} F.functor G.functor
  inferInstance

/-- The category `Fun_C(M, N)` of cocontinuous `C`-module functors from `M` to `N`. A morphism
from `F` to `G` is a module transformation: a natural transformation `η` for which the composites
`F (c ⊙ₗ m) ≅ c ⊙ₗ F m ⟶ c ⊙ₗ G m` and `F (c ⊙ₗ m) ⟶ G (c ⊙ₗ m) ≅ c ⊙ₗ G m` agree.

See more: brochier-jordan-snyder-dualizability p.53
See more: dsps-dualizable-tensor-categories p.40 -/
noncomputable instance category : Category.{u} (CocontinuousModuleFunctor M N) where
  Hom F G := Shrink.{u} (transformations F G)
  id F := equivShrink _ ⟨𝟙 F.functor, id_mem_transformations F⟩
  comp η θ := equivShrink _ ⟨((equivShrink _).symm η).1 ≫ ((equivShrink _).symm θ).1,
    comp_mem_transformations ((equivShrink _).symm η).2 ((equivShrink _).symm θ).2⟩
  id_comp η := by simp
  comp_id η := by simp
  assoc η θ κ := by simp

/-- The natural transformation underlying a morphism of `Fun_C(M, N)`. -/
noncomputable def natTrans {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G) :
    F.functor ⟶ G.functor :=
  ((equivShrink (transformations F G)).symm η).1

/-- The natural transformation underlying a morphism of `Fun_C(M, N)` is a module
transformation. -/
theorem isLeftModuleTransformation {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G) :
    (natTrans η).IsLeftModuleTransformation C.carrier :=
  ((equivShrink (transformations F G)).symm η).2

/-- The morphism of `Fun_C(M, N)` given by a module transformation. -/
noncomputable def homMk {F G : CocontinuousModuleFunctor M N} (η : F.functor ⟶ G.functor)
    (h : η.IsLeftModuleTransformation C.carrier) : F ⟶ G :=
  equivShrink (transformations F G) ⟨η, h⟩

/-- The natural transformation underlying the morphism given by a module transformation. -/
@[simp]
theorem natTrans_homMk {F G : CocontinuousModuleFunctor M N} (η : F.functor ⟶ G.functor)
    (h : η.IsLeftModuleTransformation C.carrier) : natTrans (homMk η h) = η := by
  simp [natTrans, homMk]

/-- A morphism of `Fun_C(M, N)` is determined by its natural transformation. -/
theorem natTrans_injective {F G : CocontinuousModuleFunctor M N} :
    Function.Injective (natTrans : (F ⟶ G) → (F.functor ⟶ G.functor)) :=
  Subtype.val_injective.comp (equivShrink (transformations F G)).symm.injective

/-- Two morphisms of `Fun_C(M, N)` with the same components are equal. -/
@[ext]
theorem hom_ext {F G : CocontinuousModuleFunctor M N} {η θ : F ⟶ G}
    (h : ∀ m, (natTrans η).app m = (natTrans θ).app m) : η = θ :=
  natTrans_injective (NatTrans.ext (funext h))

/-- The natural transformation underlying an identity morphism. -/
@[simp]
theorem natTrans_id (F : CocontinuousModuleFunctor M N) : natTrans (𝟙 F) = 𝟙 F.functor :=
  congrArg Subtype.val ((equivShrink (transformations F F)).symm_apply_apply _)

/-- The natural transformation underlying a composite. -/
@[simp]
theorem natTrans_comp {F G H : CocontinuousModuleFunctor M N} (η : F ⟶ G) (θ : G ⟶ H) :
    natTrans (η ≫ θ) = natTrans η ≫ natTrans θ :=
  congrArg Subtype.val ((equivShrink (transformations F H)).symm_apply_apply _)

/-- The components of an isomorphism followed by those of its inverse are identities. -/
@[reassoc (attr := simp)]
theorem natTrans_hom_inv_id_app {F G : CocontinuousModuleFunctor M N} (e : F ≅ G)
    (m : M.carrier) : (natTrans e.hom).app m ≫ (natTrans e.inv).app m = 𝟙 (F.functor.obj m) := by
  rw [← NatTrans.comp_app, ← natTrans_comp, e.hom_inv_id, natTrans_id, NatTrans.id_app]

/-- The components of the inverse of an isomorphism followed by its own are identities. -/
@[reassoc (attr := simp)]
theorem natTrans_inv_hom_id_app {F G : CocontinuousModuleFunctor M N} (e : F ≅ G)
    (m : M.carrier) : (natTrans e.inv).app m ≫ (natTrans e.hom).app m = 𝟙 (G.functor.obj m) :=
  natTrans_hom_inv_id_app e.symm m

/-- The inverse of a natural isomorphism that is a module transformation is a module
transformation. -/
theorem isLeftModuleTransformation_inv {F G : CocontinuousModuleFunctor M N}
    (e : F.functor ≅ G.functor) (h : e.hom.IsLeftModuleTransformation C.carrier) :
    e.inv.IsLeftModuleTransformation C.carrier := fun c m => by
  rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), e.hom_inv_id_app_assoc, ← reassoc_of% (h c m),
    ← MonoidalLeftAction.actionHomRight_comp, e.hom_inv_id_app]
  simp

/-- The isomorphism of `Fun_C(M, N)` given by a natural isomorphism that is a module
transformation. -/
@[simps]
noncomputable def isoMk {F G : CocontinuousModuleFunctor M N} (e : F.functor ≅ G.functor)
    (h : e.hom.IsLeftModuleTransformation C.carrier) : F ≅ G where
  hom := homMk e.hom h
  inv := homMk e.inv (isLeftModuleTransformation_inv e h)
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- The morphisms between two objects of `Fun_C(M, N)` form an abelian group. -/
noncomputable instance homAddCommGroup (F G : CocontinuousModuleFunctor M N) :
    AddCommGroup (F ⟶ G) :=
  inferInstanceAs (AddCommGroup (Shrink.{u} (transformations F G)))

/-- The morphisms between two objects of `Fun_C(M, N)` form a vector space. -/
noncomputable instance homModule (F G : CocontinuousModuleFunctor M N) : Module k (F ⟶ G) :=
  inferInstanceAs (Module k (Shrink.{u} (transformations F G)))

/-- Morphisms are added as natural transformations. -/
@[simp]
theorem natTrans_add {F G : CocontinuousModuleFunctor M N} (η θ : F ⟶ G) :
    natTrans (η + θ) = natTrans η + natTrans θ :=
  congrArg Subtype.val (equivShrink_symm_add (α := transformations F G) η θ)

/-- Scalars multiply morphisms as natural transformations. -/
@[simp]
theorem natTrans_smul {F G : CocontinuousModuleFunctor M N} (r : k) (η : F ⟶ G) :
    natTrans (r • η) = r • natTrans η :=
  congrArg Subtype.val (equivShrink_symm_smul (α := transformations F G) r η)

/-- The category `Fun_C(M, N)` is preadditive: morphisms are added as natural transformations. -/
noncomputable instance preadditive : Preadditive (CocontinuousModuleFunctor M N) where
  homGroup := homAddCommGroup
  add_comp F G H η θ κ := by ext; simp
  comp_add F G H η θ κ := by ext; simp

/-- The category `Fun_C(M, N)` is linear: scalars multiply the components of a morphism. -/
noncomputable instance linear : Linear k (CocontinuousModuleFunctor M N) where
  homModule := homModule
  smul_comp F G H r η θ := by ext; simp
  comp_smul F G H η r θ := by ext; simp

variable (M N) in
/-- The functor from `Fun_C(M, N)` to the category of functors from `M` to `N`. -/
@[simps]
noncomputable def forget : CocontinuousModuleFunctor M N ⥤ M.carrier ⥤ N.carrier where
  obj F := F.functor
  map η := natTrans η

end CocontinuousModuleFunctor

end Published5
