/-
Faithful module categories.
-/
import Canon.TensorCat.ModuleCategory

/-!
# Faithful module categories

The unit object of a multitensor category `C` is a direct sum `𝟙 = ⨁ᵢ 𝟙ᵢ` of simple objects,
the simple direct summands of `𝟙`.  A module category `M` over `C` is faithful when each `𝟙ᵢ`
acts on `M` by a nonzero functor.

* `TensorCat.IsFaithfulModule k C M`: the module category `M` over `C` is faithful.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A module category `M` over a multitensor category `C` is faithful when every simple direct
summand `S` of the unit object of `C` acts on `M` by a nonzero functor: some object `S ⊙ₗ m` is
not a zero object.  For a decomposition `𝟙 = ⨁ᵢ 𝟙ᵢ` of the unit object into simple objects, the
simple direct summands of `𝟙` are the `𝟙ᵢ` up to isomorphism, so the condition says that no
functor `m ↦ 𝟙ᵢ ⊙ₗ m` is zero.

See more: egno-tensor-categories p.173
See more: egno-tensor-categories p.173
Convention: a direct summand of the unit object is an object `S` with morphisms `S ⟶ 𝟙` and `𝟙 ⟶ S` composing to the identity of `S`; this names no decomposition of the unit object. -/
def IsFaithfulModule (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsMultitensor k C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M] : Prop :=
  ∀ S : C, Simple S → (∃ (i : S ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ S), i ≫ p = 𝟙 S) →
    ∃ m : M, ¬ IsZero (S ⊙ₗ m)

end TensorCat
