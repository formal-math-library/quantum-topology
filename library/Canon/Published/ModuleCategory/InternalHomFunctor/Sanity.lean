/-
Tests for the internal Hom functor of a right module category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.Published.ModuleCategory.InternalHomFunctor
import Mathlib

/-!
# Tests for the internal Hom functor of a right module category

* The canonical morphism does not depend on the choice of the right adjoint.
* If a monoidal category acts on itself and `m` has a left dual `Y`, then `Hom(m, n) = Y ⊗ n` and
  the canonical morphism is the associator.
* For vector spaces of dimensions `a` and `b` the internal Hom has dimension `a * b`.
* For sets `m`, `n`, `X` the internal Hom is the set of functions, and the canonical morphism from
  pairs of a function and an element of `X` to functions `m → n × X` is not invertible: the
  category of sets has no duals.
* For the unit object of a monoidal category acting on itself, the functor to modules is an
  equivalence.
* For the left action of the monoidal opposite, the canonical morphism is that of the internal Hom
  of left module categories.
-/

namespace Published.ModuleCategory

namespace InternalHomFunctorSanity

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

universe v u₁ u₂

section Choice

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalRightAction C D]

/-- Property. The choice of the internal Homs is harmless: for every right adjoint `G` of
`X ↦ m ⊙ᵣ X`, the isomorphism from `G` to the chosen one carries the morphism that corresponds to
the associativity constraint followed by the evaluation to the canonical morphism. -/
theorem rightAdjointUniq_internalHomTensor (m : D) [(actionLeft C m).IsLeftAdjoint] {G : D ⥤ C}
    (adj : actionLeft C m ⊣ G) (n : D) (X : C) :
    adj.homEquiv _ _ ((αᵣ m (G.obj n) X).hom ≫ adj.counit.app n ⊵ᵣ X) ≫
        (adj.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft C m))).hom.app (n ⊙ᵣ X) =
      (adj.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft C m))).hom.app n ▷ X ≫
        internalHomTensor m n X := by
  have h (n : D) : m ⊴ᵣ (adj.rightAdjointUniq
      (Adjunction.ofIsLeftAdjoint (actionLeft C m))).hom.app n ≫ internalHomEv m n =
        adj.counit.app n := adj.rightAdjointUniq_hom_app_counit _ n
  apply hom_ext
  have h' : m ⊴ᵣ (adj.homEquiv _ _ ((αᵣ m (G.obj n) X).hom ≫ adj.counit.app n ⊵ᵣ X)) ≫
      adj.counit.app (n ⊙ᵣ X) = (αᵣ m (G.obj n) X).hom ≫ adj.counit.app n ⊵ᵣ X :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [actionHomRight_comp_assoc, actionHomRight_comp_assoc, h, internalHomTensor_ev, h',
    actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc, ← comp_actionHomLeft, h]
  rfl

end Choice

section Regular

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]

/-- Example. If `C` acts on itself and `m` has a left dual `Y`, then `Hom(m, n) = Y ⊗ n`, and the
canonical morphism `(Y ⊗ n) ⊗ X ⟶ Y ⊗ (n ⊗ X)` is the associator. -/
theorem exists_iso_tensorLeft (Y m : C) [ExactPairing Y m] [(actionLeft C m).IsLeftAdjoint] :
    ∃ e : tensorLeft Y ≅ (actionLeft C m).rightAdjoint, ∀ n X : C,
      (α_ Y n X).hom ≫ e.hom.app (n ⊗ X) = e.hom.app n ▷ X ≫ internalHomTensor m n X := by
  let adj : actionLeft C m ⊣ tensorLeft Y := tensorLeftAdjunction Y m
  refine ⟨adj.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft C m)), fun n X => ?_⟩
  refine Eq.trans ?_ (rightAdjointUniq_internalHomTensor m adj n X)
  congr 1
  refine (Equiv.symm_apply_eq (adj.homEquiv _ _)).mp ?_
  rw [Adjunction.homEquiv_counit]
  change m ◁ (α_ Y n X).hom ≫ m ◁ 𝟙 _ ≫ (α_ m Y (n ⊗ X)).inv ≫ ε_ Y m ▷ (n ⊗ X) ≫ (λ_ _).hom =
    (α_ m (Y ⊗ n) X).inv ≫ (m ◁ 𝟙 _ ≫ (α_ m Y n).inv ≫ ε_ Y m ▷ n ≫ (λ_ n).hom) ▷ X
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  monoidal

/-- The structure morphism of the internal Hom functor is inverse to the canonical morphism. -/
theorem internalHomTensor_δᵣ_hom {D : Type u₂} [Category.{v} D] [MonoidalRightAction C D]
    [LeftRigidCategory C] (m : D) [(actionLeft C m).IsLeftAdjoint] (n : D) (X : C) :
    internalHomTensor m n X ≫
      (Functor.OplaxRightLinear.δᵣ (internalHomModuleFunctor m).functor n X).hom = 𝟙 _ :=
  congrArg Mod.Hom.hom (IsIso.hom_inv_id (internalHomModTensor m n X))

/-- Example. If every object of `C` has a left dual and `C` acts on itself, then the module
`Hom(m, n)` is `ᘁm ⊗ n`, naturally in `n`, and the structure isomorphism
`ᘁm ⊗ (n ⊗ X) ≅ (ᘁm ⊗ n) ⊗ X` is the inverse of the associator. -/
theorem exists_iso_leftDual [LeftRigidCategory C] (m : C) [(actionLeft C m).IsLeftAdjoint] :
    ∃ e : ∀ n : C, (ᘁm : C) ⊗ n ≅ ((internalHomModuleFunctor (C := C) m).functor.obj n).X,
      (∀ (n n' : C) (f : n ⟶ n'), (ᘁm : C) ◁ f ≫ (e n').hom =
        (e n).hom ≫ ((internalHomModuleFunctor m).functor.map f).hom) ∧
      ∀ n X : C, (α_ (ᘁm : C) n X).inv ≫ (e n).hom ▷ X = (e (n ⊗ X)).hom ≫
        (Functor.OplaxRightLinear.δᵣ (internalHomModuleFunctor m).functor n X).hom := by
  obtain ⟨e, he⟩ := exists_iso_tensorLeft (ᘁm : C) m
  refine ⟨fun n => e.app n, fun n n' f => e.hom.naturality f, fun n X => ?_⟩
  refine (Iso.inv_comp_eq _).mpr ?_
  refine ((Category.comp_id _).symm.trans
    (congrArg (e.hom.app n ▷ X ≫ ·) (internalHomTensor_δᵣ_hom m n X).symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Functor.OplaxRightLinear.δᵣ
    (internalHomModuleFunctor (C := C) m).functor n X).hom) (he n X).symm).trans
      (Category.assoc _ _ _))

/-- A module over an algebra whose unit is invertible has the trivial action. -/
theorem smul_eq_of_isIso_one {A : C} [MonObj A] [IsIso η[A]] (M : Mod C A) :
    γ[A, M.X] = inv η[A] ▷ M.X ≫ (λ_ M.X).hom := by
  have h : η[A] ▷ M.X ≫ γ[A, M.X] = (λ_ M.X).hom := ModObj.one_smul_self A M.X
  rw [← h, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Example. For the unit object of `C` acting on itself, the algebra of internal endomorphisms is
the unit algebra, and the internal Hom functor is an equivalence with the category of its
modules. -/
theorem isEquivalence_internalHomModuleFunctor [LeftRigidCategory C]
    [(actionLeft C (𝟙_ C)).IsLeftAdjoint] :
    (internalHomModuleFunctor (C := C) (𝟙_ C)).functor.IsEquivalence := by
  let adj : actionLeft C (𝟙_ C) ⊣ 𝟭 C := Adjunction.id.ofNatIsoLeft (leftUnitorNatIso C).symm
  have : (actionLeft C (𝟙_ C)).IsEquivalence :=
    Functor.isEquivalence_of_iso (leftUnitorNatIso C).symm
  have : (actionLeft C (𝟙_ C)).rightAdjoint.IsEquivalence := Functor.isEquivalence_of_iso
    (adj.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft C (𝟙_ C))))
  have : IsIso η[(internalEnd (A := C) (𝟙_ C)).X] := by
    have h₁ : IsIso ((Adjunction.ofIsLeftAdjoint (actionLeft C (𝟙_ C))).unit.app (𝟙_ C)) :=
      inferInstance
    have h₂ : IsIso ((actionLeft C (𝟙_ C)).rightAdjoint.map (ρ_ (𝟙_ C)).hom) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  have h {M N : Mod C (internalEnd (A := C) (𝟙_ C)).X} (f : M.X ⟶ N.X) :
      γ[(internalEnd (A := C) (𝟙_ C)).X, M.X] ≫ f =
        (internalEnd (A := C) (𝟙_ C)).X ◁ f ≫ γ[(internalEnd (A := C) (𝟙_ C)).X, N.X] := by
    rw [smul_eq_of_isIso_one, smul_eq_of_isIso_one, whisker_exchange_assoc, Category.assoc,
      leftUnitor_naturality]
  exact
    { faithful := ⟨fun h =>
        (actionLeft C (𝟙_ C)).rightAdjoint.map_injective (congrArg Mod.Hom.hom h)⟩
      full := ⟨fun f =>
        have ⟨g, hg⟩ := (actionLeft C (𝟙_ C)).rightAdjoint.map_surjective f.hom
        ⟨g, Mod.hom_ext _ _ hg⟩⟩
      essSurj := ⟨fun M =>
        have e := (actionLeft C (𝟙_ C)).rightAdjoint.objObjPreimageIso M.X
        ⟨(actionLeft C (𝟙_ C)).rightAdjoint.objPreimage M.X,
          ⟨⟨Mod.Hom.mk' e.hom (h (M := (internalHomMod (𝟙_ C)).obj _) _),
            Mod.Hom.mk' e.inv (h (N := (internalHomMod (𝟙_ C)).obj _) _),
            Mod.hom_ext _ _ e.hom_inv_id, Mod.hom_ext _ _ e.inv_hom_id⟩⟩⟩⟩ }

end Regular

section FiniteDimensional

/-- Value. For finite-dimensional vector spaces `m` and `n`, the module `Hom(m, n)` has dimension
`dim m * dim n`. -/
theorem finrank_internalHom (m n : FGModuleCat.{0} ℚ) [LeftRigidCategory (FGModuleCat.{0} ℚ)]
    [(actionLeft (FGModuleCat.{0} ℚ) m).IsLeftAdjoint] :
    Module.finrank ℚ ((internalHomModuleFunctor (C := FGModuleCat.{0} ℚ) m).functor.obj n).X =
      Module.finrank ℚ m * Module.finrank ℚ n := by
  let _ : ExactPairing (FGModuleCat.FGModuleCatDual ℚ m) m :=
    BraidedCategory.exactPairing_swap m (FGModuleCat.FGModuleCatDual ℚ m)
  have ⟨e, _⟩ := exists_iso_tensorLeft (FGModuleCat.FGModuleCatDual ℚ m) m
  refine (FGModuleCat.isoToLinearEquiv (e.app n)).finrank_eq.symm.trans ?_
  exact (Module.finrank_tensorProduct (R := ℚ) (S := ℚ) (M := Module.Dual ℚ m) (M' := n)).trans
    (congrArg (· * _) Subspace.dual_finrank_eq)

end FiniteDimensional

section Types

/-- The functor `X ↦ m × X` on types has a right adjoint. -/
theorem isLeftAdjoint_actionLeft_type (m : Type) : (actionLeft Type m).IsLeftAdjoint :=
  inferInstanceAs (tensorLeft m).IsLeftAdjoint

/-- Value. An internal Hom of types has as many elements as there are functions. -/
theorem card_internalHom (m n : Type) [(actionLeft Type m).IsLeftAdjoint] :
    Nat.card ((actionLeft Type m).rightAdjoint.obj n) = Nat.card (m → n) := by
  refine Nat.card_congr ?_
  refine (Equiv.funUnique PUnit.{1} _).symm.trans (TypeCat.homEquiv.symm.trans ?_)
  refine ((Adjunction.ofIsLeftAdjoint (actionLeft Type m)).homEquiv PUnit n).symm.trans ?_
  exact TypeCat.homEquiv.trans (Equiv.arrowCongr (Equiv.prodPUnit m) (Equiv.refl n))

/-- Non-example. Without duals the canonical morphism need not be invertible: for types it goes
from a set with two elements to the four functions from two elements to two elements. -/
theorem not_isIso_internalHomTensor [(actionLeft Type Bool).IsLeftAdjoint] :
    ¬ IsIso (internalHomTensor (C := Type) (D := Type) Bool PUnit Bool) := by
  intro h
  have := Nat.card_congr (asIso (internalHomTensor (C := Type) (D := Type) Bool PUnit Bool)).toEquiv
  rw [card_internalHom] at this
  change Nat.card ((actionLeft Type Bool).rightAdjoint.obj PUnit × Bool) =
    Nat.card (Bool → PUnit × Bool) at this
  rw [Nat.card_prod, card_internalHom] at this
  simp [Nat.card_eq_fintype_card] at this

end Types

section LeftAction

open MonoidalOpposite

open scoped MonoidalLeftAction

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalRightAction C D] [MonoidalLeftAction.HasInternalHom Cᴹᵒᵖ D]

/-- Two morphisms into an internal Hom of a left module category agree if they agree after
evaluation. -/
theorem left_hom_ext {m n : D} {X : Cᴹᵒᵖ}
    {f g : X ⟶ (MonoidalLeftAction.internalHomFunctor Cᴹᵒᵖ m).obj n}
    (h : f ⊵ₗ m ≫ MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n =
      g ⊵ₗ m ≫ MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n) : f = g :=
  ((MonoidalLeftAction.internalHomAdjunction Cᴹᵒᵖ m).homEquiv X n).symm.injective
    (((MonoidalLeftAction.internalHomAdjunction Cᴹᵒᵖ m).homEquiv_counit X n f).trans
      (h.trans ((MonoidalLeftAction.internalHomAdjunction Cᴹᵒᵖ m).homEquiv_counit X n g).symm))

/-- A morphism out of `X ⊙ₗ m` is its transpose followed by the evaluation. -/
theorem left_homEquiv_ev {X : Cᴹᵒᵖ} {m n : D} (g : X ⊙ₗ m ⟶ n) :
    (MonoidalLeftAction.internalHomAdjunction Cᴹᵒᵖ m).homEquiv X n g ⊵ₗ m ≫
      MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n = g :=
  ((MonoidalLeftAction.internalHomAdjunction Cᴹᵒᵖ m).homEquiv_counit X n _).symm.trans
    (Equiv.symm_apply_apply _ g)

/-- Property. A right module category over `C` is a left module category over the monoidal opposite
of `C`. The internal Homs agree, and the canonical morphisms are the structure morphisms of the
internal Hom functor of the left module category. -/
theorem exists_iso_internalHomFunctor (m : D) [(actionLeft C m).IsLeftAdjoint] :
    ∃ e : ∀ n : D, mop ((actionLeft C m).rightAdjoint.obj n) ≅
        (MonoidalLeftAction.internalHomFunctor Cᴹᵒᵖ m).obj n,
      ∀ (n : D) (X : C), (internalHomTensor m n X).mop ≫ (e (n ⊙ᵣ X)).hom =
        mop X ◁ (e n).hom ≫ Functor.LaxLeftLinear.μₗ
          (MonoidalLeftAction.internalHomFunctor Cᴹᵒᵖ m) (mop X) n := by
  let f (n : D) : mop ((actionLeft C m).rightAdjoint.obj n) ⟶
      (MonoidalLeftAction.internalHomFunctor Cᴹᵒᵖ m).obj n :=
    (MonoidalLeftAction.internalHomAdjunction Cᴹᵒᵖ m).homEquiv _ _ (internalHomEv m n)
  have hf (n : D) : f n ⊵ₗ m ≫ MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n = internalHomEv m n :=
    left_homEquiv_ev _
  let g (n : D) : ((MonoidalLeftAction.internalHomFunctor Cᴹᵒᵖ m).obj n).unmop ⟶
      (actionLeft C m).rightAdjoint.obj n :=
    (Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv _ _
      (MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n)
  have hg (n : D) : m ⊴ᵣ g n ≫ internalHomEv m n = MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n :=
    homEquiv_ev m _
  refine ⟨fun n => ⟨f n, (g n).mop, ?_, ?_⟩, fun n X => ?_⟩
  · apply Quiver.Hom.unmop_inj
    apply hom_ext
    change m ⊴ᵣ ((f n).unmop ≫ g n) ≫ internalHomEv m n = m ⊴ᵣ 𝟙 _ ≫ internalHomEv m n
    rw [actionHomRight_comp_assoc, hg, actionHomRight_id, Category.id_comp]
    exact hf n
  · apply left_hom_ext
    rw [MonoidalLeftAction.comp_actionHomLeft_assoc, hf, MonoidalLeftAction.id_actionHomLeft,
      Category.id_comp]
    exact hg n
  · apply left_hom_ext
    rw [MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.comp_actionHomLeft_assoc]
    have h : Functor.LaxLeftLinear.μₗ (MonoidalLeftAction.internalHomFunctor Cᴹᵒᵖ m)
        (mop X) n ⊵ₗ m ≫ MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m (mop X ⊙ₗ n) =
          (MonoidalLeftAction.actionAssocIso (mop X) _ m).hom ≫
            mop X ⊴ₗ MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n := left_homEquiv_ev _
    have h₁ : (internalHomTensor m n X).mop ⊵ₗ m ≫ f (n ⊙ᵣ X) ⊵ₗ m ≫
        MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m (n ⊙ᵣ X) =
          (αᵣ m ((actionLeft C m).rightAdjoint.obj n) X).hom ≫ internalHomEv m n ⊵ᵣ X :=
      (congrArg _ (hf _)).trans (internalHomTensor_ev m n X)
    have h₂ : (mop X ◁ f n) ⊵ₗ m ≫ (MonoidalLeftAction.actionAssocIso (mop X) _ m).hom ≫
        mop X ⊴ₗ MonoidalLeftAction.internalHomEv Cᴹᵒᵖ m n =
          (αᵣ m ((actionLeft C m).rightAdjoint.obj n) X).hom ≫ internalHomEv m n ⊵ᵣ X := by
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp, hf]
      rfl
    exact h₁.trans (h₂.symm.trans (congrArg _ h.symm))

end LeftAction

end InternalHomFunctorSanity

end Published.ModuleCategory
