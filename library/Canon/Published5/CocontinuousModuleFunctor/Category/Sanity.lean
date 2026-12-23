/-
Tests for the category of cocontinuous module functors.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
import Canon.CategoryTheory.Monoidal.Module.Transformation.Sanity
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Lemmas.Published5.KernelFunctor
import Canon.Lemmas.Published5.ModuleFunctorPointwise
import Canon.Lemmas.PrTensor.RegularAut
import Canon.Published5.CocontinuousModuleFunctor.Category

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor.Category`

* The morphisms are the module transformations, added and multiplied by scalars componentwise, and a
  morphism is an isomorphism when its components are.
* `Fun_C(M, N)` is the full subcategory of the category `LeftModuleFunctor` of right exact module
  functors on those that preserve small colimits.
* `Fun_C(M, N)` has small colimits, computed at each object of `M`.
* Evaluation at the unit object is an equivalence from `Fun_C(C, N)` to `N`. In particular a
  morphism is determined by its component at the unit object, which does not hold for all natural
  transformations.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction

open Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

section Morphisms

variable {M : BimodCatB C D} {N : BimodCatB C E}

/-- The morphisms between two cocontinuous module functors are the module transformations: a
morphism is determined by its natural transformation, and the natural transformations that occur are
those compatible with the isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
theorem natTrans_injective_range (F G : CocontinuousModuleFunctor M N) :
    Function.Injective (natTrans : (F ⟶ G) → (F.functor ⟶ G.functor)) ∧
      Set.range (natTrans : (F ⟶ G) → (F.functor ⟶ G.functor)) =
        {η | ∀ (c : C.carrier) (m : M.carrier),
          δₗ F.functor c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δₗ G.functor c m} :=
  ⟨natTrans_injective, Set.ext fun η =>
    ⟨fun ⟨θ, hθ⟩ => hθ ▸ isLeftModuleTransformation θ, fun h => ⟨homMk η h, natTrans_homMk η h⟩⟩⟩

/-- A morphism of module functors is an isomorphism when all its components are. -/
theorem isIso_iff_app {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G) :
    IsIso η ↔ ∀ m, IsIso ((natTrans η).app m) := by
  refine ⟨fun _ m => ⟨(natTrans (inv η)).app m, natTrans_hom_inv_id_app (asIso η) m,
    natTrans_inv_hom_id_app (asIso η) m⟩, fun h => ?_⟩
  have : IsIso (natTrans η) := NatIso.isIso_of_isIso_app _
  have e : η = (isoMk (asIso (natTrans η)) (isLeftModuleTransformation η)).hom :=
    natTrans_injective (natTrans_homMk _ _).symm
  rw [e]
  infer_instance

/-- Morphisms of module functors are added and multiplied by scalars componentwise. -/
theorem natTrans_smul_add_app {F G : CocontinuousModuleFunctor M N} (a : k) (η θ : F ⟶ G)
    (m : M.carrier) :
    (natTrans (a • η + θ)).app m = a • (natTrans η).app m + (natTrans θ).app m := by
  simp

/-- The category of cocontinuous module functors has all small colimits, and they are computed at
each object of the source. -/
theorem hasColimitsOfSize_preservesColimitsOfSize_evaluation :
    HasColimitsOfSize.{u, u} (CocontinuousModuleFunctor M N) ∧
      ∀ m : M.carrier, PreservesColimitsOfSize.{u, u}
        (forget M N ⋙ (evaluation M.carrier N.carrier).obj m) := by
  refine ⟨⟨fun J _ => ⟨fun K => ?_⟩⟩, fun m => (isCocontinuousLinear_evaluation M N m).2.2⟩
  obtain ⟨t, ht⟩ := exists_pointwise_cocone K
  obtain ⟨ht'⟩ := nonempty_isColimit_of_pointwise t fun m => (ht m).some
  exact ⟨⟨t, ht'⟩⟩

variable (M N) in
/-- The functor from `Fun_C(M, N)` to the category of right exact module functors from `M` to
`N`. -/
noncomputable def toLeftModuleFunctor :
    CocontinuousModuleFunctor M N ⥤ LeftModuleFunctor k C.carrier M.carrier N.carrier where
  obj F :=
    { functor := F.functor
      leftLinear := F.leftLinear
      isRightExactLinear :=
        have := F.isCocontinuousLinear.2.2
        ⟨F.isCocontinuousLinear.1, F.isCocontinuousLinear.2.1, inferInstance⟩ }
  map η := ⟨natTrans η, (ModuleTransformationSanity.isLeftModuleTransformation_iff_isLeftLinear
    (natTrans η)).1 (isLeftModuleTransformation η)⟩
  map_id F := Subtype.ext (natTrans_id F)
  map_comp η θ := Subtype.ext (natTrans_comp η θ)

variable (M N) in
/-- The category of cocontinuous module functors is the full subcategory of the category of right
exact module functors on those that preserve small colimits. -/
theorem toLeftModuleFunctor_full_faithful_essImage :
    (toLeftModuleFunctor M N).Full ∧ (toLeftModuleFunctor M N).Faithful ∧
      ∀ G, (toLeftModuleFunctor M N).essImage G ↔ PreservesColimitsOfSize.{u, u} G.functor := by
  refine ⟨⟨fun {F G} η => ⟨homMk η.1 ?_, ?_⟩⟩, ⟨fun {F G} η θ h => ?_⟩, fun G => ⟨?_, fun h => ?_⟩⟩
  · exact (ModuleTransformationSanity.isLeftModuleTransformation_iff_isLeftLinear _).2 η.2
  · exact Subtype.ext (natTrans_homMk _ _)
  · have h' : ((toLeftModuleFunctor M N).map η).1 = ((toLeftModuleFunctor M N).map θ).1 := by
      rw [h]
    exact natTrans_injective h'
  · rintro ⟨F, ⟨e⟩⟩
    have := F.isCocontinuousLinear.2.2
    let e' : F.functor ≅ G.functor :=
      ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
    exact preservesColimits_of_natIso e'
  · exact ⟨⟨G.functor, ⟨G.isRightExactLinear.1, G.isRightExactLinear.2.1, h⟩⟩, ⟨Iso.refl _⟩⟩

end Morphisms

section Regular

variable {N : BimodCatB C E}

/-- A morphism of module functors on a tensor category is determined by its component at the unit
object. -/
theorem eq_of_app_unit {F G : CocontinuousModuleFunctor (BimodCatB.regular C) N} (η θ : F ⟶ G)
    (h : (natTrans η).app (𝟙_ C.carrier) = (natTrans θ).app (𝟙_ C.carrier)) : η = θ :=
  (evalUnitEquivalence N).functor.map_injective h

variable (N) in
/-- Evaluation at the unit object is an equivalence from the category of cocontinuous module
functors from a tensor category `C` to a bimodule category `N` to the category `N`. -/
theorem isEquivalence_evaluation_unit :
    (forget (BimodCatB.regular C) N ⋙
      (evaluation C.carrier N.carrier).obj (𝟙_ C.carrier)).IsEquivalence :=
  inferInstanceAs (evalUnitEquivalence N).functor.IsEquivalence

/-- Not every natural transformation between the functors underlying two module functors is a
morphism. On the representations of the group with two elements the action of the non-trivial
element is a natural endomorphism of the identity functor. It is the identity at the unit object and
not at the representation on functions. -/
theorem exists_natTrans_ne (k : Type u) [Field k] :
    ∃ (C : TensCat k) (F : CocontinuousModuleFunctor (BimodCatB.regular C) (BimodCatB.regular C))
      (θ : F.functor ⟶ F.functor), ∀ η : F ⟶ F, natTrans η ≠ θ := by
  let F : CocontinuousModuleFunctor (BimodCatB.regular (KernelFunctor.repTensCat k ℤˣ))
      (BimodCatB.regular (KernelFunctor.repTensCat k ℤˣ)) :=
    { functor := 𝟭 _
      leftLinear := TensorCat.leftLinearId
      isCocontinuousLinear := isCocontinuousLinear_id k }
  refine ⟨_, F, (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ)).hom, fun η h => ?_⟩
  have hη : η = 𝟙 F := by
    refine eq_of_app_unit η (𝟙 F) ?_
    rw [h, natTrans_id]
    exact Action.Hom.ext rfl
  rw [hη, natTrans_id] at h
  exact PrTensorLemmas.actionCentralAut_hom_app_functionRep_ne_id k ℤˣ
    (show (-1 : ℤˣ) ≠ 1 by decide) (NatTrans.congr_app h.symm _)

end Regular

end Published5.CocontinuousModuleFunctor
