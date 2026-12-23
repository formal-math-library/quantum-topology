import Canon.TensorCat.TwoModular
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Perfect modular categories

Let `C` be a 2-modular category, with the cocompletion `ι : C ⥤ Ĉ`, the coend `F = ∫ X ⊗ X∨`
in `Ĉ`, its pairing `ω : F ⊗ F ⟶ 𝟙` and the projection `π : F ⟶ f` to the quotient
`f = F / Ann ω` by the annihilator of the pairing.  The category is perfect modular when the
annihilator of the pairing is zero; the projection `π` is then an isomorphism.

## Main definitions

* `TensorCat.IsPerfectModular k ι θ F i ω π`: the category `C` with the twist `θ`, the coend
  `F`, its pairing `ω` and the quotient `π : F ⟶ f` is a perfect modular category.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D]

/-- The `k`-linear braided category `C` with duals and with the automorphism `θ` of its identity
functor is a perfect modular category, for the coend `F = ∫^{X ∈ C} X ⊗ X∨` in `Ĉ` with the
morphisms `i_X : X ⊗ X∨ ⟶ F`, the pairing `ω : F ⊗ F ⟶ 𝟙` and the projection `π : F ⟶ f` to the
quotient `f = F / Ann ω`: the category is 2-modular for these data, and

* (PM) the annihilator of `ω` is zero: there is an inclusion `incl : K ⟶ F` of the annihilator
  of `ω`, the largest subobject of `F` with `ω ∘ (incl ⊗ F) = 0`, whose source `K` is a zero
  object.

Convention: `F`, `ω`, `f`, `π` and the category `Ĉ` in which they live are arguments, and being 2-modular for them is `TensorCat.IsTwoModular`, with its conventions; the annihilator `Ann ω` is asked to exist, as a largest subobject that `ω` kills in the first variable, and is unique up to isomorphism.

See more: lyubashenko-invariants-mcg p.11
See more: lyubashenko-invariants-mcg p.11 -/
def IsPerfectModular (k : Type w) [Field k] [Preadditive C] [Linear k C] (ι : C ⥤ D) [ι.Monoidal]
    (θ : 𝟭 C ≅ 𝟭 C) (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D) {f : D}
    (π : F ⟶ f) : Prop :=
  IsTwoModular k ι θ F i ω π ∧
    ∃ (K : D) (incl : K ⟶ F), IsPairingAnnihilator ω incl ∧ IsZero K

end TensorCat
