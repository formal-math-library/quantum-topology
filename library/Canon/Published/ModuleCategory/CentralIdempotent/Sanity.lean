/-
Tests for central idempotents of a module category.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.Published.ModuleCategory.CentralIdempotent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tests for central idempotents of a module category

* The central idempotents are the idempotent endomorphisms of the identity as a module functor.
* A direct sum of two module categories has the projection onto the first one as a central
  idempotent.
* Where idempotents split, a central idempotent splits the module category: it is the identity on
  some objects and zero on others, both kinds are preserved by the action, there are no morphisms
  between them, and every object is a direct sum of the two.
* The projection is not central for the action of all endofunctors, as these may exchange the two
  summands. Twice the identity commutes with every additive action, but is not idempotent.
-/

namespace Published.ModuleCategory

namespace CentralIdempotentSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M]

/-- Example. The identity is a central idempotent. -/
theorem isCentralIdempotent_id : IsCentralIdempotent C (𝟙 (𝟭 M)) where
  comp_self := by simp
  app_action c m := by simp

variable (C M) in
/-- The identity functor of a module category is a module functor. -/
@[instance_reducible]
def idLeftLinear : (𝟭 M).LeftLinear C where
  μₗ c m := 𝟙 (c ⊙ₗ m)
  δₗ c m := 𝟙 (c ⊙ₗ m)
  μₗ_comp_δₗ c m := Category.id_comp (𝟙 (c ⊙ₗ m))
  δₗ_comp_μₗ c m := Category.id_comp (𝟙 (c ⊙ₗ m))

/-- Property. The central idempotents are the idempotent endomorphisms of the identity functor as a
module functor. -/
theorem isCentralIdempotent_iff (e : 𝟭 M ⟶ 𝟭 M) :
    letI := idLeftLinear C M
    IsCentralIdempotent C e ↔ e ≫ e = e ∧ NatTrans.IsLeftModuleTransformation C e := by
  refine ⟨fun h => ⟨h.comp_self, fun c m => ?_⟩, fun h => ⟨h.1, fun c m => ?_⟩⟩
  · exact (Category.id_comp _).trans ((h.app_action c m).symm.trans (Category.comp_id _).symm)
  · exact (Category.comp_id _).symm.trans ((h.2 c m).symm.trans (Category.id_comp _))

end General

section Splitting

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M] {e : 𝟭 M ⟶ 𝟭 M}

/-- Property. The objects on which a central idempotent is the identity are preserved by the
action. -/
theorem app_action_eq_id (he : IsCentralIdempotent C e) (c : C) {m : M} (hm : e.app m = 𝟙 m) :
    e.app (c ⊙ₗ m) = 𝟙 (c ⊙ₗ m) := by
  rw [he.app_action, hm]
  exact actionHomRight_id c m

/-- Property. The objects on which a central idempotent is zero are preserved by an action with
`c ⊴ₗ 0 = 0`. -/
theorem app_action_eq_zero [HasZeroMorphisms M] (he : IsCentralIdempotent C e) (c : C)
    [((curriedAction C M).obj c).PreservesZeroMorphisms] {m : M} (hm : e.app m = 0) :
    e.app (c ⊙ₗ m) = 0 := by
  rw [he.app_action, hm]
  exact ((curriedAction C M).obj c).map_zero m m

omit [MonoidalLeftAction C M] in
/-- Property. There are no nonzero morphisms between an object on which an endomorphism of the
identity functor is the identity and one on which it is zero. -/
theorem hom_eq_zero [HasZeroMorphisms M] {m n : M} (hm : e.app m = 𝟙 m) (hn : e.app n = 0) :
    (∀ f : m ⟶ n, f = 0) ∧ ∀ f : n ⟶ m, f = 0 := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have h := e.naturality f
    rw [hm, hn] at h
    exact (Category.id_comp f).symm.trans (h.symm.trans comp_zero)
  · have h := e.naturality f
    rw [hm, hn] at h
    exact (Category.comp_id f).symm.trans (h.trans zero_comp)

/-- Property. Where idempotents split, every object is the direct sum of one on which a central
idempotent is the identity and one on which it is zero. -/
theorem exists_iso_biprod [Preadditive M] [IsIdempotentComplete M] [HasBinaryBiproducts M]
    (he : IsCentralIdempotent C e) (m : M) :
    ∃ m₁ m₂ : M, e.app m₁ = 𝟙 m₁ ∧ e.app m₂ = 0 ∧ Nonempty (m ≅ m₁ ⊞ m₂) := by
  obtain ⟨p, hp⟩ : ∃ p : ∀ n : M, n ⟶ n, ∀ n, e.app n = p n := ⟨e.app, fun _ => rfl⟩
  have hn {a b : M} (f : a ⟶ b) : f ≫ p b = p a ≫ f := by
    rw [← hp, ← hp]
    exact e.naturality f
  have hm : p m ≫ p m = p m := by
    rw [← hp]
    exact congr_app he.comp_self m
  obtain ⟨m₁, i₁, q₁, h₁, h₁'⟩ := IsIdempotentComplete.idempotents_split m (p m) hm
  obtain ⟨m₂, i₂, q₂, h₂, h₂'⟩ := IsIdempotentComplete.idempotents_split m (𝟙 m - p m)
    (Idempotents.idem_of_id_sub_idem _ hm)
  have e₁ : e.app m₁ = 𝟙 m₁ := by
    rw [hp, ← Category.comp_id (p m₁), ← h₁, ← Category.assoc, ← hn, ← h₁', reassoc_of% h₁]
  have e₂ : e.app m₂ = 0 := by
    have h : i₂ ≫ p m = 0 := by
      rw [← sub_sub_cancel (𝟙 m) (p m), ← h₂', Preadditive.comp_sub, reassoc_of% h₂,
        Category.comp_id, sub_self]
    rw [hp, ← Category.comp_id (p m₂), ← h₂, ← Category.assoc, ← hn, h, zero_comp]
  refine ⟨m₁, m₂, e₁, e₂, ⟨⟨biprod.lift q₁ q₂, biprod.desc i₁ i₂, ?_, ?_⟩⟩⟩
  · rw [biprod.lift_desc, h₁', h₂', add_sub_cancel]
  · ext
    · simp [h₁]
    · simp [(hom_eq_zero e₁ e₂).1 (i₁ ≫ q₂)]
    · simp [(hom_eq_zero e₁ e₂).2 (i₂ ≫ q₁)]
    · simp [h₂]

end Splitting

section Projection

/-- The projection of a direct sum of two categories onto the first summand, as an endomorphism of
the identity functor: it is the identity on the first component of each object and zero on the
second. -/
def projection (M₁ M₂ : Type*) [Category* M₁] [Category* M₂] [HasZeroMorphisms M₂] :
    𝟭 (M₁ × M₂) ⟶ 𝟭 (M₁ × M₂) where
  app m := (𝟙 m.1, 0)
  naturality m n f := by
    ext <;> simp

/-- Example. The projection of a direct sum of two module categories onto the first summand is a
central idempotent. -/
theorem isCentralIdempotent_projection {C : Type*} [Category* C] [MonoidalCategory C]
    (M₁ M₂ : Type*) [Category* M₁] [Category* M₂] [HasZeroMorphisms M₂]
    [MonoidalLeftAction C M₁] [MonoidalLeftAction C M₂]
    [∀ c : C, ((curriedAction C M₂).obj c).PreservesZeroMorphisms] :
    IsCentralIdempotent C (projection M₁ M₂) where
  comp_self := by
    ext m
    · exact Category.comp_id _
    · exact comp_zero
  app_action c m := by
    refine Prod.ext (actionHomRight_id c m.1).symm ?_
    exact (((curriedAction C M₂).obj c).map_zero m.2 m.2).symm

attribute [local instance] endofunctorMonoidalCategory

/-- The action of the endofunctors of a category on it. -/
@[instance_reducible]
def endofunctorAction (D : Type*) [Category* D] : MonoidalLeftAction (D ⥤ D)ᴹᵒᵖ D :=
  actionOfMonoidalFunctorToEndofunctorMop (𝟭 (D ⥤ D)ᴹᵒᵖ)

attribute [local instance] endofunctorAction

/-- Non-example. Let all endofunctors of the direct sum of two copies of the vector spaces over `ℚ`
act on it. The projection onto the first summand is not a central idempotent, as the exchange of the
two summands does not commute with it. -/
theorem not_isCentralIdempotent_projection :
    ¬ IsCentralIdempotent
      ((ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) ⥤ (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ))ᴹᵒᵖ
      (projection (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) := by
  intro h
  have h := congrArg Prod.fst
    (h.app_action (.mop (CategoryTheory.Prod.swap _ _)) (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ))
  have h : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := h
  exact one_ne_zero (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h)

/-- Non-example. Twice the identity is an endomorphism of the identity functor of the vector spaces
over `ℚ` which commutes with the action of the vector spaces by the tensor product, but it is not a
central idempotent, as it is not idempotent. -/
theorem not_isCentralIdempotent_two :
    ∃ e : 𝟭 (ModuleCat.{0} ℚ) ⟶ 𝟭 (ModuleCat.{0} ℚ),
      (∀ c m : ModuleCat.{0} ℚ, e.app (c ⊙ₗ m) = c ⊴ₗ e.app m) ∧
        ¬ IsCentralIdempotent (ModuleCat.{0} ℚ) e := by
  refine ⟨𝟙 _ + 𝟙 _, fun c m => ?_, fun h => ?_⟩
  · have h : c ◁ (𝟙 m + 𝟙 m) = 𝟙 (c ⊗ m) + 𝟙 (c ⊗ m) := by
      rw [MonoidalPreadditive.whiskerLeft_add, whiskerLeft_id]
    exact h.symm
  · have h : (𝟙 (ModuleCat.of ℚ ℚ) + 𝟙 _) ≫ (𝟙 (ModuleCat.of ℚ ℚ) + 𝟙 _) = 𝟙 _ + 𝟙 _ :=
      congr_app h.comp_self (ModuleCat.of ℚ ℚ)
    have h : (1 + 1 + (1 + 1) : ℚ) = 1 + 1 := by
      simpa using congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h
    exact two_ne_zero (one_add_one_eq_two.symm.trans (add_eq_left.mp h))

end Projection

end CentralIdempotentSanity

end Published.ModuleCategory
