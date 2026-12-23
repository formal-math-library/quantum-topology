import Canon.Published.ModuleCategory.InternalCohom
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the internal co-Hom of a module category

* Two internal co-Hom functors of one object are isomorphic by a unique isomorphism that respects
  the adjunctions.
* In a category with duals the internal co-Hom of `m` at `n` is the dual of the internal Hom from
  `n` to `m`.
* Every object of a module category over a finite tensor category has an internal co-Hom.
* In a monoidal category acting on itself, an object `V` with a dual `W` has the internal co-Hom
  `n ↦ n ⊗ W`.
* The two-element type has no internal co-Hom for the category of types acting on itself, though it
  has an internal Hom.
-/

namespace Published.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

universe v₁ u₁ v₂ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The defining bijections. -/
theorem InternalCohom.exists_homEquiv {m : M} (h : InternalCohom C m) :
    ∃ e : ∀ (n : M) (X : C), (h.functor.obj n ⟶ X) ≃ (n ⟶ X ⊙ₗ m),
      (∀ {n n' : M} {X : C} (f : n' ⟶ n) (g : h.functor.obj n ⟶ X),
        e n' X (h.functor.map f ≫ g) = f ≫ e n X g) ∧
      ∀ {n : M} {X X' : C} (g : h.functor.obj n ⟶ X) (f : X ⟶ X'),
        e n X' (g ≫ f) = e n X g ≫ f ⊵ₗ m :=
  ⟨fun n X => h.adj.homEquiv n X, fun f g => h.adj.homEquiv_naturality_left f g,
    fun g f => h.adj.homEquiv_naturality_right g f⟩

/-- An internal co-Hom functor is unique up to a unique isomorphism. -/
theorem InternalCohom.existsUnique_iso {m : M} (h h' : InternalCohom C m) :
    ∃! e : h.functor ≅ h'.functor,
      ∀ n, h.adj.unit.app n ≫ e.hom.app n ⊵ₗ m = h'.adj.unit.app n := by
  refine ⟨h.adj.leftAdjointUniq h'.adj, fun n => h.adj.unit_leftAdjointUniq_hom_app h'.adj n,
    fun e he => ?_⟩
  ext n
  apply (h.adj.homEquiv n _).injective
  rw [h.adj.homEquiv_leftAdjointUniq_hom_app h'.adj, h.adj.homEquiv_unit]
  exact he n

/-- In a category with duals, the internal co-Hom of `m` at `n` is the dual of the internal Hom from
`n` to `m`. -/
theorem InternalCohom.nonempty_obj_iso_dual [RightRigidCategory C] {m n : M}
    (h : InternalCohom C m) (ih : ∀ x : M, TensorCat.InternalHom C n x) (D : C)
    [ExactPairing D (ih m).obj] : Nonempty (h.functor.obj n ≅ D) := by
  have (X : C) : IsIso (TensorCat.Ostrik.tau ih X m) := TensorCat.Ostrik.isIso_tau ih X Xᘁ m
  let e (X : C) : (D ⟶ X) ≃ (n ⟶ X ⊙ₗ m) :=
    ((((λ_ D).symm.homFromEquiv.trans (tensorRightHomEquiv (𝟙_ C) D (ih m).obj X)).trans
      (asIso (TensorCat.Ostrik.tau ih X m)).homToEquiv).trans
        ((ih (X ⊙ₗ m)).homEquiv (𝟙_ C)).symm).trans (λₗ n).homFromEquiv
  have key {X : C} (g : D ⟶ X) : e X g = (λₗ n).inv ≫
      (tensorRightHomEquiv (𝟙_ C) D (ih m).obj X ((λ_ D).hom ≫ g) ≫
        TensorCat.Ostrik.tau ih X m) ⊵ₗ n ≫ (ih (X ⊙ₗ m)).ev :=
    congrArg ((λₗ n).inv ≫ ·) ((ih (X ⊙ₗ m)).homEquiv_symm_apply _)
  have he {X X' : C} (g : D ⟶ X) (f : X ⟶ X') : e X' (g ≫ f) = e X g ≫ f ⊵ₗ m := by
    rw [key, key, ← Category.assoc (λ_ D).hom, tensorRightHomEquiv_naturality, Category.assoc,
      TensorCat.Ostrik.tau_naturality_left]
    simp only [comp_actionHomLeft, Category.assoc, TensorCat.Ostrik.ihomMap_ev]
  let d (X : C) : (h.functor.obj n ⟶ X) ≃ (n ⟶ X ⊙ₗ m) := h.adj.homEquiv n X
  refine ⟨Coyoneda.ext _ _ (fun {X} f => (e X).symm (d X f)) (fun {X} f => (d X).symm (e X f))
    (fun f => ?_) (fun f => ?_) fun f g => ?_⟩
  · rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rw [he]
    exact h.adj.homEquiv_naturality_right_symm _ _

end General

/-- Every object of a module category over a finite tensor category has an internal co-Hom. -/
theorem nonempty_internalCohom {k : Type v₁} [Field k] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [TensorCat.IsFiniteAbelian k C]
    {M : Type u₂} [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [TensorCat.IsModuleCategory k C M] (m : M) : Nonempty (InternalCohom C m) := by
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian k (C := M)
  subst ha
  have : (actionRight C m).Additive :=
    ⟨fun {_ _} f g => TensorCat.ActionLinear.add_actionHomLeft k f g m⟩
  have : (actionRight C m).Linear k :=
    ⟨fun f r => TensorCat.ActionLinear.smul_actionHomLeft r f m⟩
  have := TensorCat.IsModuleCategory.preservesFiniteLimits_actionRight (k := k) (C := C) m
  have := TensorCat.IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits (k := k)
    (actionRight C m) (TensorCat.IsLocallyFinite.finite_hom (k := k))
  exact ⟨⟨_, Adjunction.ofIsRightAdjoint (actionRight C m)⟩⟩

/-- In a monoidal category acting on itself, the internal co-Hom of an object `V` with a dual `W` is
`n ↦ n ⊗ W`. -/
theorem nonempty_iso_tensorRight {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (W V : C)
    [ExactPairing W V] (h : InternalCohom C V) : Nonempty (h.functor ≅ tensorRight W) :=
  ⟨h.adj.leftAdjointUniq ((tensorRightAdjunction W V).ofNatIsoRight (Iso.refl _))⟩

/-- For the category of types acting on itself by products, the two-element type has no internal
co-Hom: the product with it does not preserve the one-element type. -/
theorem isEmpty_internalCohom_bool : IsEmpty (InternalCohom (Type) (Bool : Type)) := by
  refine ⟨fun h => ?_⟩
  have h1 : (h.adj.homEquiv PUnit PUnit).symm (TypeCat.ofHom fun x => (x, true)) =
      (h.adj.homEquiv PUnit PUnit).symm (TypeCat.ofHom fun x => (x, false)) := by
    ext
  have h2 := (h.adj.homEquiv PUnit PUnit).symm.injective h1
  have h3 := congrArg (fun f => (f PUnit.unit).2) h2
  exact Bool.noConfusion h3

end Published.ModuleCategory
