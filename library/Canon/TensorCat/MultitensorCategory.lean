/-
Multitensor categories over a field.
-/
import Canon.TensorCat.Basic

/-!
# Multitensor categories

`TensorCat.IsMultitensorCategory k C` says that a `k`-linear monoidal category `C` is a
multitensor category: it is locally finite, it is rigid, and the tensor product of morphisms
is bilinear. This is the class `TensorCat.IsMultitensor k C`, which states the bilinearity
through Mathlib's classes `MonoidalPreadditive` and `MonoidalLinear`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A multitensor category over `k` is a locally finite `k`-linear abelian category with a
monoidal structure that is rigid, that is, every object has a right and a left dual, and whose
tensor product is bilinear on morphisms: the map `(f, g) ↦ f ⊗ g` from pairs of morphisms
`X ⟶ Y` and `X' ⟶ Y'` to morphisms `X ⊗ X' ⟶ Y ⊗ Y'` is `k`-linear in each variable.

Convention: the field `k` is arbitrary; the source takes it algebraically closed.

See more: egno-tensor-categories p.82
See more: egno-tensor-categories p.82 -/
def IsMultitensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  IsLocallyFinite k C ∧ Nonempty (RigidCategory C) ∧
    ∀ {X Y X' Y' : C} (a : k) (f f' : X ⟶ Y) (g g' : X' ⟶ Y'),
      (a • f + f') ⊗ₘ g = a • (f ⊗ₘ g) + f' ⊗ₘ g ∧
        f ⊗ₘ (a • g + g') = a • (f ⊗ₘ g) + f ⊗ₘ g'

end TensorCat
