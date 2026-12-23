/-
The state space of a disjoint union in the universal construction.
-/
import Canon.Lemmas.Links2.UniversalConstruction.Union

/-!
# The state space of a disjoint union

The universal construction makes a state space for every object of a monoidal category, such as a
category of cobordisms with the disjoint union, from an invariant of its closed objects.  For a
topological quantum field theory the state space of a disjoint union is the tensor product of the
state spaces of the parts.

## Main definition

* `Published2.UniversalConstruction.tensorEquiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Published2.UniversalConstruction

variable {C : Type*} [Category* C] [MonoidalCategory C] {k : Type*} [Field k]

/-- The **state space of a disjoint union** as a tensor product, for a multiplicative invariant `θ`
of the closed objects of a monoidal category: the isomorphism from `V(A) ⊗ V(B)` to `V(A ⊗ B)` that
sends the tensor product of the vectors of two states to the vector of the two states side by side.

It exists if the state space of `A ⊗ B` is spanned by the vectors of split states, the pairs of a
state of `A` and a state of `B` side by side.

See more: bcgp-non-semisimple-tqft p.2
See more: carqueville-runkel-introductory-lectures-tqft p.11
Convention: over a field; for any monoidal category, in place of that of cobordisms with the disjoint union. -/
def tensorEquiv {θ : (𝟙_ C ⟶ 𝟙_ C) → k} (hθ : ∀ f g, θ (f ≫ g) = θ f * θ g) {A B : C}
    (hs : ∀ x'', vector (closedValue θ (A ⊗ B)) x'' ∈
      Submodule.span k {v | ∃ x x', vector (closedValue θ (A ⊗ B)) (sideBySide x x') = v}) :
    Space (closedValue θ A) ⊗[k] Space (closedValue θ B) ≃ₗ[k] Space (closedValue θ (A ⊗ B)) :=
  .ofBijective (union θ A B) ⟨injective_union hθ A B, by
    rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
    refine hom_ext fun x'' => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_le.2 ?_ (hs x''))
    rintro _ ⟨x, x', rfl⟩
    exact ⟨_, union_tmul θ x x'⟩⟩

end Published2.UniversalConstruction

end
