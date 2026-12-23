/-
The disjoint union of vectors of the universal construction.
-/
import Canon.Lemmas.Links2.UniversalConstruction.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Disjoint unions in the universal construction

Let `θ` be an invariant of the closed objects of a monoidal category, the endomorphisms of the unit.
In a category of cobordisms with the disjoint union these are the closed manifolds.  The universal
construction makes a state space `V(A)` for every object `A`: its states are the morphisms from the
unit to `A`, and they are tested by the morphisms from `A` to the unit.  Two states side by side
give a map from `V(A) ⊗ V(B)` to `V(A ⊗ B)`.

## Main definition

* `Published2.UniversalConstruction.union`: this map.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Published2.UniversalConstruction

variable {C : Type*} [Category* C] [MonoidalCategory C] {k : Type*} [CommRing k]

/-- The value of an invariant `θ` of closed objects on the state `x` of `A` closed by the test
`y`. -/
def closedValue (θ : (𝟙_ C ⟶ 𝟙_ C) → k) (A : C) (x : 𝟙_ C ⟶ A) (y : A ⟶ 𝟙_ C) : k :=
  θ (x ≫ y)

/-- Two states side by side. -/
def sideBySide {A B : C} (x : 𝟙_ C ⟶ A) (x' : 𝟙_ C ⟶ B) : 𝟙_ C ⟶ A ⊗ B :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ x')

/-- A test of two states side by side, glued to the second one, is a test of the first. -/
theorem sideBySide_comp {A B : C} (x : 𝟙_ C ⟶ A) (x' : 𝟙_ C ⟶ B) (y : A ⊗ B ⟶ 𝟙_ C) :
    sideBySide x x' ≫ y = x ≫ (ρ_ A).inv ≫ A ◁ x' ≫ y := by
  simp [sideBySide, tensorHom_def, unitors_inv_equal]

/-- A test of two states side by side, glued to the first one, is a test of the second. -/
theorem sideBySide_comp' {A B : C} (x : 𝟙_ C ⟶ A) (x' : 𝟙_ C ⟶ B) (y : A ⊗ B ⟶ 𝟙_ C) :
    sideBySide x x' ≫ y = x' ≫ (λ_ B).inv ≫ x ▷ B ≫ y := by
  simp [sideBySide, tensorHom_def']

/-- The **disjoint union of vectors** of two state spaces of the universal construction, for an
invariant `θ` of the closed objects of a monoidal category: the linear map from `V(A) ⊗ V(B)` to
`V(A ⊗ B)` that sends the tensor product of the vectors of two states to the vector of the two
states side by side.

See more: bcgp-non-semisimple-tqft p.14
Convention: for any monoidal category and any function `θ`; in the source they are the decorated cobordisms with the disjoint union and their invariant. -/
def union (θ : (𝟙_ C ⟶ 𝟙_ C) → k) (A B : C) :
    Space (closedValue θ A) ⊗[k] Space (closedValue θ B) →ₗ[k] Space (closedValue θ (A ⊗ B)) :=
  TensorProduct.lift <| (Finsupp.linearCombination k fun x => Finsupp.linearCombination k fun x' =>
    vector (closedValue θ (A ⊗ B)) (sideBySide x x')).liftQ₂
    (kernel (closedValue θ A)) (kernel (closedValue θ B))
    (fun f hf => by
      refine Finsupp.lhom_ext' fun x' =>
        LinearMap.ext_ring (eq_zero_of_forall_evaluate fun y => ?_)
      refine Eq.trans ?_ ((Submodule.mem_iInf _).1 hf ((ρ_ A).inv ≫ A ◁ x' ≫ y))
      simp [Finsupp.linearCombination_apply k f, Finsupp.sum, closedValue, sideBySide_comp])
    fun f hf => by
      refine Finsupp.lhom_ext' fun x =>
        LinearMap.ext_ring (eq_zero_of_forall_evaluate fun y => ?_)
      refine Eq.trans ?_ ((Submodule.mem_iInf _).1 hf ((λ_ B).inv ≫ x ▷ B ≫ y))
      simp [Finsupp.linearCombination_apply k f, Finsupp.sum, closedValue, sideBySide_comp']

end Published2.UniversalConstruction

end
