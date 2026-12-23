/-
`∗`-operations on complex linear categories (Müger).
-/
import Canon.TensorCat.Unitary

/-!
# `∗`-operations on `ℂ`-linear categories

A `∗`-operation on a `ℂ`-linear category sends every morphism `s : X ⟶ Y` to a morphism
`s∗ : Y ⟶ X`, conjugate-linearly, reversing composition and squaring to the identity: this is a
dagger, `TensorCat.DaggerCategory`.  When the category carries a monoidal structure, a
`∗`-operation is moreover compatible with the tensor product of morphisms,
`(s ⊗ t)∗ = s∗ ⊗ t∗`.  No positivity is asked.

## Main definitions

* `TensorCat.StarOperation C M`: a `∗`-operation on the `ℂ`-linear category `C`, where `M` is
  the monoidal structure that `C` carries, if it carries one.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A `∗`-operation on a `ℂ`-linear category `C`, where `M` is the monoidal structure that `C`
carries, and is `none` if `C` carries none: a map `s ↦ s∗` from the morphisms `X ⟶ Y` to the
morphisms `Y ⟶ X`, for all objects `X` and `Y`, which is conjugate-linear,
`(a s + b t)∗ = ā s∗ + b̄ t∗`, involutive, `s∗∗ = s`, and reverses composition,
`(s ∘ t)∗ = t∗ ∘ s∗`; that is, a dagger on `C` in the sense of `DaggerCategory`.  When `C`
carries a monoidal structure, it is moreover compatible with the tensor product of morphisms,
`(s ⊗ t)∗ = s∗ ⊗ t∗`.

See more: muger-subfactors-categories-i p.11
See more: muger-subfactors-categories-i p.11 -/
class StarOperation (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    (M : Option (MonoidalCategory C)) extends DaggerCategory C where
  dagger_tensorHom (m : MonoidalCategory C) (hm : m ∈ M) {W X Y Z : C} (f : W ⟶ X)
    (g : Y ⟶ Z) : dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g

end TensorCat
