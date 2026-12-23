/-
First properties of the canonical bifunctor to the Deligne product.
-/
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Published.DeligneProduct.Bifunctor
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Properties of the canonical bifunctor to the Deligne product

* `isDeligneProduct_bifunctor`: the bifunctor exhibits its target as the Deligne product: the
  morphisms `X ⊠ Y ⟶ X' ⊠ Y'` are the tensors of morphisms, and every object is a finite direct
  sum of objects `X ⊠ Y`.
* `exists_monoidal_bifunctor`: it is a monoidal functor for monoidal categories, and braided for
  braided ones: `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y ⊗ Y')`.
* `bifunctor_map_add_left`, `bifunctor_map_add_right`, `bifunctor_map_smul`: it is bilinear.
* `bifunctor_map_eq_zero_iff`: a morphism `f ⊠ g` vanishes only if `f` or `g` does, so that the
  bifunctor does not forget a factor.
-/

namespace Published.DeligneProduct

universe w v u₁ u₂

open CategoryTheory MonoidalCategory TensorCat TensorProduct

section Linear

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The bifunctor is the functor `TensorCat.DeligneProduct.box`. -/
theorem bifunctor_eq_box : bifunctor k K L = DeligneProduct.box k K L :=
  rfl

attribute [local instance] matCompletionLinear

/-- The canonical bifunctor exhibits its target as the Deligne product of the two categories. -/
theorem isDeligneProduct_bifunctor : IsDeligneProduct k (bifunctor k K L) :=
  DeligneProduct.isDeligneProduct_box k K L

variable {K L}

/-- The morphism `f ⊠ g` is additive in `f`. -/
theorem bifunctor_map_add_left {X X' : K} {Y Y' : L} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    (bifunctor k K L).map (Prod.mkHom (f + f') g) =
      (bifunctor k K L).map (Prod.mkHom f g) + (bifunctor k K L).map (Prod.mkHom f' g) := by
  ext ⟨⟩ ⟨⟩
  exact TensorProduct.add_tmul f f' g

/-- The morphism `f ⊠ g` is additive in `g`. -/
theorem bifunctor_map_add_right {X X' : K} {Y Y' : L} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    (bifunctor k K L).map (Prod.mkHom f (g + g')) =
      (bifunctor k K L).map (Prod.mkHom f g) + (bifunctor k K L).map (Prod.mkHom f g') := by
  ext ⟨⟩ ⟨⟩
  exact TensorProduct.tmul_add f g g'

/-- A scalar moves from one factor of `f ⊠ g` to the other. -/
theorem bifunctor_map_smul {X X' : K} {Y Y' : L} (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    (bifunctor k K L).map (Prod.mkHom (a • f) g) =
      (bifunctor k K L).map (Prod.mkHom f (a • g)) := by
  ext ⟨⟩ ⟨⟩
  exact TensorProduct.smul_tmul a f g

/-- The morphism `f ⊠ g` vanishes only if one of `f` and `g` does. -/
theorem bifunctor_map_eq_zero_iff {X X' : K} {Y Y' : L} (f : X ⟶ X') (g : Y ⟶ Y') :
    (bifunctor k K L).map (Prod.mkHom f g) = 0 ↔ f = 0 ∨ g = 0 := by
  obtain ⟨e, he⟩ := (isDeligneProduct_bifunctor k K L).exists_homEquiv X X' Y Y'
  rw [← he, e.map_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Module.forall_dual_apply_eq_zero_iff k f, ← Module.forall_dual_apply_eq_zero_iff k g]
    by_contra hfg
    push Not at hfg
    obtain ⟨⟨φ, hφ⟩, ψ, hψ⟩ := hfg
    have h1 := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ) h
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, map_zero] at h1
    exact mul_ne_zero hφ hψ h1
  · rcases h with rfl | rfl
    · exact TensorProduct.zero_tmul _ g
    · exact TensorProduct.tmul_zero _ f

end Linear

section Example

attribute [local instance] matCompletionLinear

/-- For vector spaces over the rational numbers the object `ℚ ⊠ ℚ` has only scalar endomorphisms. -/
theorem finrank_end_bifunctor :
    Module.finrank ℚ
      (End ((bifunctor ℚ (ModuleCat ℚ) (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ))) =
        1 := by
  have e : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) ≃ₗ[ℚ] ℚ :=
    (ModuleCat.homLinearEquiv (S := ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)
  let P : LinearProduct ℚ (ModuleCat ℚ) (ModuleCat ℚ) := (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ)
  have e₂ : (P ⟶ P) ≃ₗ[ℚ] ℚ := (TensorProduct.congr e e).trans (TensorProduct.lid ℚ ℚ)
  exact ((embeddingHomLinearEquiv ℚ (LinearProduct ℚ (ModuleCat ℚ) (ModuleCat ℚ)) P P).symm.trans
    e₂).finrank_eq.trans (Module.finrank_self ℚ)

end Example

section Braided

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- For braided monoidal categories the canonical bifunctor is a braided monoidal functor. -/
theorem exists_monoidal_bifunctor :
    ∃ _ : (bifunctor k K L).Monoidal, IsProdBraided (bifunctor k K L) :=
  ⟨DeligneProduct.boxMonoidal k K L, DeligneProduct.isProdBraided_box k K L⟩

end Braided

end Published.DeligneProduct
