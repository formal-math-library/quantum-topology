/-
Tests for induction to the Drinfeld centre on a module category.
-/
import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Links.TensorCategory.ActionCoend
import Canon.Published.TensorCategory.CentralInduction
import Mathlib

/-!
# Tests for induction to the Drinfeld centre on a module category

* In a fusion category over an algebraically closed field a central object that is induced from `V`,
  in the sense of `CategoryTheory.Center.IsInducedObject`, acts on every module category by an
  induced action.
* The transpose of a natural transformation is the only morphism of module functors that restricts
  to it.
* The action of the unit object on vector spaces is not induced from the zero space.
-/

namespace Published.TensorCategory

namespace CentralInductionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

section Center

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {V : C}

/-- Two central objects that are induced from `V` are isomorphic, by an isomorphism that respects
the units. -/
theorem exists_iso_of_isInducedObject {Y Y' : Center C} {i : V ⟶ Y.1} {i' : V ⟶ Y'.1}
    (h : Center.IsInducedObject Y i) (h' : Center.IsInducedObject Y' i') :
    ∃ e : Y ≅ Y', i ≫ e.hom.f = i' := by
  obtain ⟨a, ha⟩ := (h Y').2 i'
  obtain ⟨b, hb⟩ := (h' Y).2 i
  dsimp only at ha hb
  refine ⟨⟨a, b, (h Y).1 ?_, (h' Y').1 ?_⟩, ha⟩
  · change i ≫ a.f ≫ b.f = i ≫ 𝟙 _
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · change i' ≫ b.f ≫ a.f = i' ≫ 𝟙 _
    rw [← Category.assoc, hb, ha, Category.comp_id]

end Center

section General

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
  {V : C} {Y : DrinfeldCenter C} {i : V ⟶ (DrinfeldCenter.forget C).obj Y}

/-- Property. The transpose of `t` restricts to `t` along the unit. -/
theorem unit_transpose (h : IsInducedAction k M Y i) {F : ModuleEnd k C M}
    (t : actionLeft M V ⟶ F.toFunctor) :
    (curriedAction C M).map i ≫ ModuleEnd.natTrans (h.transpose t) = t :=
  (Equiv.ofBijective _ (h F)).apply_symm_apply t

/-- Property. The transpose is the only morphism of module functors that restricts to `t`. -/
theorem eq_transpose (h : IsInducedAction k M Y i) {F : ModuleEnd k C M}
    (s : (DrinfeldCenter.forget _).obj (centralAction k M Y) ⟶ F) :
    h.transpose ((curriedAction C M).map i ≫ ModuleEnd.natTrans s) = s :=
  (Equiv.ofBijective _ (h F)).symm_apply_apply s

/-- A conjugation coend that stays universal on `M` acts by an induced action. -/
theorem isInducedAction_center [LeftRigidCategory C] (K : ConjCoend V) (hK : IsActionCoend M K) :
    IsInducedAction k M (K.center : DrinfeldCenter C) K.ι := by
  have h₁ (F : ModuleEnd k C M)
      (s : (DrinfeldCenter.forget _).obj (centralAction k M (K.center : DrinfeldCenter C)) ⟶ F) :
      (∀ {m m' : M} (f : m ⟶ m'), K.T ⊴ₗ f ≫ (ModuleEnd.natTrans s).app m' =
        (ModuleEnd.natTrans s).app m ≫ F.toFunctor.map f) ∧
      (∀ (c : C) (m : M), ((αₗ K.T c m).inv ≫ K.β c ⊵ₗ m ≫ (αₗ c K.T m).hom) ≫
        c ⊴ₗ (ModuleEnd.natTrans s).app m =
          (ModuleEnd.natTrans s).app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m) :=
    ⟨fun f => (ModuleEnd.natTrans s).naturality f, fun c m => ModuleEnd.δₗ_natTrans s c m⟩
  refine fun F => ⟨fun s s' h => ?_, fun t => ?_⟩
  · obtain ⟨s₀, -, h₀⟩ := hK.existsUnique F.toFunctor
      (fun m => ((curriedAction C M).map K.ι ≫ ModuleEnd.natTrans s).app m)
      (fun f => ((curriedAction C M).map K.ι ≫ ModuleEnd.natTrans s).naturality f)
    refine ModuleEnd.hom_ext fun m => ?_
    exact (congrFun (h₀ _ ⟨(h₁ F s).1, (h₁ F s).2, fun m => rfl⟩) m).trans
      (congrFun (h₀ _ ⟨(h₁ F s').1, (h₁ F s').2, fun m => (NatTrans.congr_app h m).symm⟩) m).symm
  · obtain ⟨s, ⟨h₂, h₃, h₄⟩, -⟩ := hK.existsUnique F.toFunctor t.app fun f => t.naturality f
    exact ⟨⟨⟨s, fun _ _ f => h₂ f⟩, h₃⟩, NatTrans.ext (funext h₄)⟩

/-- Property. The property of an induced action only depends on the central object and the unit up
to isomorphism. -/
theorem isInducedAction_of_iso (h : IsInducedAction k M Y i) {Y' : DrinfeldCenter C} (e : Y ≅ Y') :
    IsInducedAction k M Y' (i ≫ (DrinfeldCenter.forget C).map e.hom) := by
  intro F
  let a : (DrinfeldCenter.forget _).obj (centralAction k M Y) ≅
      (DrinfeldCenter.forget _).obj (centralAction k M Y') :=
    (DoubleCentralizer.toModuleEnd k C M).mapIso e
  convert (h F).comp (a.homFromEquiv (Z := F)).symm.bijective using 1
  funext s
  exact NatTrans.ext (funext fun m => (eq_whisker (comp_actionHomLeft i
    ((DrinfeldCenter.forget C).map e.hom) m) ((ModuleEnd.natTrans s).app m)).trans
      (Category.assoc _ _ _))

end General

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- Example. In a fusion category every object `V` has an induced object of the centre that acts on
a given module category by an action induced from `V`. -/
theorem exists_isInducedAction (V : C) :
    ∃ (Y : DrinfeldCenter C) (i : V ⟶ (DrinfeldCenter.forget C).obj Y),
      Center.IsInducedObject (C := C) Y i ∧ IsInducedAction k M Y i := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k C)
  have hb : HasFiniteBiproducts C := by
    obtain ⟨ab, h⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst h
    exact Abelian.hasFiniteBiproducts
  let K := CenterInduction.conjCoend (fun a : SimpleClass C => ((a.out)ᘁ : C)) V h
  exact ⟨K.center, K.ι, fun Z => (K.homEquiv Z).bijective,
    isInducedAction_center K (isActionCoend_conjCoend _ V h)⟩

/-- Property. In a fusion category every object of the centre that is induced from `V` acts on a
module category by an action induced from `V`. -/
theorem isInducedAction_of_isInducedObject {V : C} (Y : DrinfeldCenter C)
    (i : V ⟶ (DrinfeldCenter.forget C).obj Y)
    (hi : Center.IsInducedObject (C := C) Y i) : IsInducedAction k M Y i := by
  obtain ⟨Y', i', hi', h⟩ := exists_isInducedAction k M V
  obtain ⟨e, he⟩ := exists_iso_of_isInducedObject hi' hi
  exact he ▸ isInducedAction_of_iso h e

end Fusion

section VectorSpaces

universe u

variable (K : Type u) [Field K]

/-- The tensor product of vector spaces is right exact. -/
theorem preservesFiniteColimits_vectorSpace (V : FGModuleCat.{u} K) :
    PreservesFiniteColimits (actionLeft (FGModuleCat.{u} K) V) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft V))

attribute [local instance] preservesFiniteColimits_vectorSpace

/-- Non-example. The action of the unit object on vector spaces is not induced from the zero space:
a morphism of module functors need not vanish. -/
theorem not_isInducedAction_zero :
    ¬ IsInducedAction K (FGModuleCat.{u} K) (V := FGModuleCat.of K PUnit.{u + 1})
      (𝟙_ (DrinfeldCenter (FGModuleCat.{u} K))) 0 := fun h => by
  have h₁ : 𝟙 ((DrinfeldCenter.forget _).obj (centralAction K (FGModuleCat.{u} K)
      (𝟙_ (DrinfeldCenter (FGModuleCat.{u} K))))) = 0 :=
    (h _).1 (NatTrans.ext (funext fun m =>
      have hz := ActionLinear.zero_actionHomLeft K (FGModuleCat.of K PUnit.{u + 1}) (𝟙_ _) m
      ((eq_whisker hz _).trans zero_comp).trans ((eq_whisker hz _).trans zero_comp).symm))
  have h₂ := congrArg (fun f : 𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⟶ 𝟙_ _ ⊗ 𝟙_ _ =>
    TensorProduct.lid K K (f.hom.hom ((1 : K) ⊗ₜ[K] (1 : K))))
      (NatTrans.congr_app (congrArg ModuleEnd.natTrans h₁) (𝟙_ (FGModuleCat.{u} K)))
  have h₃ : TensorProduct.lid K K ((1 : K) ⊗ₜ[K] (1 : K)) = TensorProduct.lid K K 0 := h₂
  simp at h₃

end VectorSpaces

end CentralInductionSanity

end Published.TensorCategory
