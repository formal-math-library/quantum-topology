/-
Tests for the state space of a disjoint union in the universal construction.
-/
import Canon.Lemmas.Links2.UniversalConstruction.Union
import Canon.Published2.UniversalConstruction.Tensor
import Canon.Published2.UniversalConstruction.Union.Sanity

/-!
# Tests for the state space of a disjoint union

The isomorphism is determined by its values at the vectors of states.  For vector spaces the
conditions hold, and it is the tensor product of two vectors.
-/

noncomputable section

namespace Published2.UniversalConstruction.TensorSanity

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] {k : Type*} [Field k]
  {θ : (𝟙_ C ⟶ 𝟙_ C) → k} (hθ : ∀ f g, θ (f ≫ g) = θ f * θ g) {A B : C}
  (hs : ∀ x'', vector (closedValue θ (A ⊗ B)) x'' ∈
    Submodule.span k {v | ∃ x x', vector (closedValue θ (A ⊗ B)) (sideBySide x x') = v})

/-- The value at the vectors of two states. -/
theorem tensorEquiv_tmul (x : 𝟙_ C ⟶ A) (x' : 𝟙_ C ⟶ B) :
    tensorEquiv hθ hs (vector (closedValue θ A) x ⊗ₜ vector (closedValue θ B) x') =
      vector (closedValue θ (A ⊗ B)) (sideBySide x x') :=
  union_tmul θ x x'

/-- The isomorphism is determined by its values at the vectors of two states. -/
theorem eq_tensorEquiv
    {e : Space (closedValue θ A) ⊗[k] Space (closedValue θ B) ≃ₗ[k] Space (closedValue θ (A ⊗ B))}
    (he : ∀ x x', e (vector (closedValue θ A) x ⊗ₜ vector (closedValue θ B) x') =
      vector (closedValue θ (A ⊗ B)) (sideBySide x x')) : e = tensorEquiv hθ hs :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext (hom_ext fun x => hom_ext fun x' =>
    (he x x').trans (tensorEquiv_tmul hθ hs x x').symm))

end General

/-- **Vector spaces.**  The closed objects are the linear maps of the field to itself, which are
numbers.  The state space of a vector space `A` is `A` itself, the states being the vectors of `A`.
The two conditions hold, and the isomorphism is the identity of `A ⊗ B`. -/
theorem exists_tensorEquiv_moduleCat (k : Type u) [Field k] :
    ∃ e : ∀ A : ModuleCat.{u} k, A ≃ₗ[k] Space (closedValue
        (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k)) A),
      (∀ A x, e A (x.hom (1 : k)) = vector _ x) ∧ ∀ A B : ModuleCat.{u} k, ∃ hθ hs,
        ∀ (a : A) (b : B), tensorEquiv hθ hs (e A a ⊗ₜ e B b) = e (A ⊗ B) (a ⊗ₜ[k] b) := by
  obtain ⟨e, he, hu⟩ := UnionSanity.exists_equiv_moduleCat k
  refine ⟨e, he, fun A B => ⟨fun f g => ?_, fun x => ?_, hu A B⟩⟩
  · refine (congrArg g.hom (mul_one (f.hom (1 : k))).symm).trans ?_
    exact map_smul g.hom (f.hom (1 : k)) (1 : k)
  · have hs {D : ModuleCat.{u} k} (d : D) : e D d =
        vector _ (ModuleCat.ofHom (LinearMap.toSpanSingleton k D d)) :=
      (congrArg (e D) (one_smul k d)).symm.trans (he D (ModuleCat.ofHom (.toSpanSingleton k D d)))
    rw [← he]
    generalize x.hom (1 : k) = t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero (e (A ⊗ B))).symm ▸ zero_mem _
    | tmul a b =>
      refine Submodule.subset_span ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k A a),
        ModuleCat.ofHom (LinearMap.toSpanSingleton k B b), (union_tmul _ _ _).symm.trans ?_⟩
      rw [← hs, ← hs]
      exact hu A B a b
    | add s t hs ht => exact (map_add (e (A ⊗ B)) s t).symm ▸ add_mem hs ht

end Published2.UniversalConstruction.TensorSanity

end
