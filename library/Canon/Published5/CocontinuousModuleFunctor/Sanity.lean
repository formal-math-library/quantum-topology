/-
Tests for cocontinuous module functors.
-/
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Lemmas.Published5.KernelFunctor
import Canon.Lemmas.PrTensor.PrComparison
import Canon.Lemmas.PrTensor.RegularAut
import Canon.Lemmas.PrTensor.TensorAdjoint
import Canon.Lemmas.PrTensor.TensorLimits
import Canon.Published5.CocontinuousModuleFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor`

* Examples: for every object `n` of a bimodule category `N` over `C` the functor `c ↦ c ⊙ₗ n` is a
  module functor from `C` to `N`, and every module functor from `C` to `N` has this form; a morphism
  of bimodule categories is a module functor for the left actions.
* The same notion in other words: cocontinuous module functors are the left module functors
  `CategoryTheory.Pr.LeftModuleFunctor` of the bicategory `CategoryTheory.Pr k`.
* Module functors preserve epimorphisms, and they need not preserve limits.
* Functors that are none: on vector spaces the internal Hom out of an infinite-dimensional space; on
  the representations of a monoid the kernel of an element, which is linear and commutes with the
  action of the vector spaces; on the representations of the group with two elements the functor
  that forgets the action, which is linear and preserves small colimits.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear

universe u

section General

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- A morphism of bimodule categories, with the isomorphisms for the left actions alone, is a
cocontinuous module functor. -/
def ofHom {M N : BimodCatB C D} (F : M ⟶ N) : CocontinuousModuleFunctor M N where
  functor := F.toBimoduleFunctor.toFunctor
  isCocontinuousLinear := ⟨F.toBimoduleFunctor.isRightExactLinear.1,
    F.toBimoduleFunctor.isRightExactLinear.2.1, F.preservesColimits⟩

/-- The functor and the isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` of the module functor given by a
morphism of bimodule categories are those of the morphism. -/
theorem ofHom_functor_δₗ {M N : BimodCatB C D} (F : M ⟶ N) (c : C.carrier) (m : M.carrier) :
    (ofHom F).functor = F.toBimoduleFunctor.toFunctor ∧
      δₗ (ofHom F).functor c m = δₗ F.toBimoduleFunctor.toFunctor c m :=
  ⟨rfl, rfl⟩

/-- For every object `n` of a bimodule category `N` over `C` some cocontinuous module functor from
`C` to `N` sends the unit object to `n`. -/
theorem exists_obj_unit_iso (N : BimodCatB C E) (n : N.carrier) :
    ∃ F : CocontinuousModuleFunctor (BimodCatB.regular C) N,
      Nonempty (F.functor.obj (𝟙_ C.carrier) ≅ n) :=
  ⟨free n, ⟨λₗ n⟩⟩

/-- A cocontinuous module functor from `C` to a bimodule category is isomorphic to the functor that
acts on its value at the unit object. -/
theorem nonempty_iso_actionRight {N : BimodCatB C E}
    (F : CocontinuousModuleFunctor (BimodCatB.regular C) N) :
    Nonempty (F.functor ≅
      MonoidalLeftAction.actionRight C.carrier (F.functor.obj (𝟙_ C.carrier))) :=
  ⟨(forget (BimodCatB.regular C) N).mapIso (isoFree F)⟩

/-- A cocontinuous module functor preserves epimorphisms. -/
theorem map_epi {M : BimodCatB C D} {N : BimodCatB C E} (F : CocontinuousModuleFunctor M N)
    {m m' : M.carrier} (f : m ⟶ m') [Epi f] : Epi (F.functor.map f) := by
  have := F.isCocontinuousLinear.2.2
  infer_instance

end General

section OlderForm

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- The category underlying a tensor category, as an object of the bicategory `Pr k`. -/
abbrev tensorPr (C : TensCat k) : Pr.{u, u, u + 1} k where
  carrier := C.carrier
  isLocallyPresentable := C.isPrTensor.locallyPresentable

/-- The category underlying a bimodule category, as an object of the bicategory `Pr k`. -/
abbrev modulePr (M : BimodCatB C D) : Pr.{u, u, u + 1} k where
  carrier := M.carrier
  isLocallyPresentable := M.isLocallyPresentable

/-- A tensor category is a tensor category in `Pr k`. -/
instance isTensorCategory_tensorPr (C : TensCat k) : Pr.IsTensorCategory k (tensorPr C) :=
  PrTensorLemmas.isTensorCategory_of_isPrTensor C.carrier C.isPrTensor

/-- A bimodule category is a left module category in `Pr k`. -/
instance isLeftModuleCategory_modulePr (M : BimodCatB C D) :
    Pr.IsLeftModuleCategory k (tensorPr C) (modulePr M) :=
  ⟨PrTensorLemmas.isBilinearCocontinuous_of_isCocontinuousBilinear _ M.leftAction_bilinear⟩

/-- Cocontinuous module functors are the left module functors in `Pr k`. -/
def equivLeftModuleFunctor (M : BimodCatB C D) (N : BimodCatB C E) :
    CocontinuousModuleFunctor M N ≃
      Pr.LeftModuleFunctor (tensorPr C) (modulePr M) (modulePr N) where
  toFun F :=
    { functor := F.functor
      additive := F.isCocontinuousLinear.1
      linear := F.isCocontinuousLinear.2.1
      preservesColimits := F.isCocontinuousLinear.2.2
      leftLinear := F.leftLinear }
  invFun F :=
    { functor := F.functor
      leftLinear := F.leftLinear
      isCocontinuousLinear := ⟨F.additive, F.linear, F.preservesColimits⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The left module functor in `Pr k` has the same underlying functor and the same isomorphisms
`F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
theorem equivLeftModuleFunctor_functor_leftLinear {M : BimodCatB C D} {N : BimodCatB C E}
    (F : CocontinuousModuleFunctor M N) :
    (equivLeftModuleFunctor M N F).functor = F.functor ∧
      (equivLeftModuleFunctor M N F).leftLinear = F.leftLinear :=
  ⟨rfl, rfl⟩

end OlderForm

section Examples

variable (k : Type u) [Field k]

/-- A cocontinuous module functor need not preserve limits. -/
theorem exists_not_preservesLimitsOfSize :
    ∃ F : CocontinuousModuleFunctor (BimodCatB.regular (BrTensCat.vect k).toTensCat)
        (BimodCatB.regular (BrTensCat.vect k).toTensCat),
      ¬ PreservesLimitsOfSize.{u, u} F.functor :=
  ⟨free (ModuleCat.of k (ℕ →₀ k)), PrTensorLemmas.not_preservesLimitsOfSize_tensorRight_finsupp k⟩

/-- On vector spaces the internal Hom out of the space of finitely supported sequences underlies no
cocontinuous module functor. -/
theorem isEmpty_iso_ihom_finsupp
    (F : CocontinuousModuleFunctor (BimodCatB.regular (BrTensCat.vect k).toTensCat)
      (BimodCatB.regular (BrTensCat.vect k).toTensCat)) :
    IsEmpty (F.functor ≅
      (ihom (ModuleCat.of k (ℕ →₀ k)) : ModuleCat.{u} k ⥤ ModuleCat.{u} k)) := by
  refine ⟨fun e => PrTensorLemmas.not_exists_adjunction_tensorLeft_finsupp k
    ⟨ihom (ModuleCat.of k (ℕ →₀ k)), ihom.adjunction _, ?_⟩⟩
  exact @preservesColimits_of_natIso (ModuleCat.{u} k) _ (ModuleCat.{u} k) _ _ _ e
    F.isCocontinuousLinear.2.2

/-- On the representations of the free monoid on one element `g` the functor that sends a
representation to the kernel of `g` is linear and commutes with the action of the vector spaces
(`KernelFunctor.kernelLeftLinear`), but it underlies no cocontinuous module functor. -/
theorem isEmpty_iso_kernelFunctor
    (F : CocontinuousModuleFunctor (KernelFunctor.repBimod k (Multiplicative ℕ))
      (BimodCatB.regular (KernelFunctor.vectTensCat k))) :
    IsEmpty (F.functor ≅ KernelFunctor.kernelFunctor k (Multiplicative.ofAdd 1)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨X, Y, f, hf, hf'⟩ := KernelFunctor.exists_epi_not_epi_map k
  refine hf' ?_
  have : Epi (F.functor.map f) := F.map_epi f
  have h : (KernelFunctor.kernelFunctor k (Multiplicative.ofAdd 1)).map f =
      e.inv.app X ≫ F.functor.map f ≫ e.hom.app Y := by simp
  rw [h]
  infer_instance

/-- Not every linear functor that preserves small colimits underlies a module functor. On the
representations of the group with two elements the functor that replaces the action by the trivial
one is linear and preserves small colimits. It sends the representation on functions to a trivial
representation, and the representation on functions is not trivial. -/
theorem exists_isCocontinuousLinear_isEmpty_iso :
    ∃ (C : TensCat k) (T : C.carrier ⥤ C.carrier), IsCocontinuousLinear k T ∧
      ∀ F : CocontinuousModuleFunctor (BimodCatB.regular C) (BimodCatB.regular C),
        IsEmpty (F.functor ≅ T) := by
  let T : Action (ModuleCat.{u} k) ℤˣ ⥤ Action (ModuleCat.{u} k) ℤˣ :=
    Action.forget (ModuleCat.{u} k) ℤˣ ⋙ PrTensorLemmas.trivialFunctor k ℤˣ
  have hT : IsCocontinuousLinear k (Action.forget (ModuleCat.{u} k) ℤˣ) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨KernelFunctor.repTensCat k ℤˣ, T,
    hT.comp k (PrTensorLemmas.isCocontinuousLinear_trivialFunctor k ℤˣ), fun F => ⟨fun e => ?_⟩⟩
  let R := PrTensorLemmas.functionRep k ℤˣ
  let φ : T.obj R ≅ R := e.symm.app R ≪≫ ((forget _ _).mapIso (isoFree F)).app R ≪≫
    whiskerLeftIso R (e.app (𝟙_ (Action (ModuleCat.{u} k) ℤˣ)) ≪≫
      (Functor.Monoidal.εIso (PrTensorLemmas.trivialFunctor k ℤˣ)).symm) ≪≫ ρ_ R
  refine PrTensorLemmas.functionRep_ρ_ne_id k ℤˣ (a := -1) (by decide) ?_
  have h : 𝟙 _ ≫ φ.hom.hom = φ.hom.hom ≫ R.ρ (-1) := φ.hom.comm (-1)
  have : IsIso φ.hom.hom := inferInstanceAs (IsIso ((Action.forget (ModuleCat.{u} k) ℤˣ).map φ.hom))
  rw [← cancel_epi φ.hom.hom, Category.comp_id, ← h, Category.id_comp]

end Examples

end Published5.CocontinuousModuleFunctor
