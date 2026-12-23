import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tambara modules

Let a monoidal category `C` act on the categories `M` and `N`. A Tambara module is a profunctor `P`
from `N` to `M`, with sets `P(a, b)` contravariant in the object `a` of `M` and covariant in the
object `b` of `N`, on which `C` acts by maps `P(a, b) → P(x ⊙ a, x ⊙ b)`. In string diagrams the
element of `P(a, b)` is a node between the strings `a` and `b`, and the string `x` passes beside it.

## Main definitions

* `Published2.TambaraStructure C P`: the structures of a Tambara module on the profunctor `P`.
-/

namespace Published2

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂ v₃ u₃ w

/-- A structure of a **Tambara module** on the profunctor `P`, the category `C` acting on `M` and on
`N`: for every object `x` of `C` a map `P(a, b) → P(x ⊙ a, x ⊙ b)`, natural in `a` and `b`,
dinatural in `x`, and compatible with the associators and unitors of the two actions, so that
`x ⊗ y` acts as `y` and then `x` do, and the unit acts trivially.

See more: standard notion (Pastro and Street, Doubles for monoidal categories)
Convention: these are left Tambara modules; in the source `M` and `N` are `C` itself, acting by its tensor product. -/
@[ext]
structure TambaraStructure (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N]
    [MonoidalLeftAction C N] (P : Mᵒᵖ ⥤ N ⥤ Type w) where
  /-- The action of `x`, the map `P(a, b) → P(x ⊙ a, x ⊙ b)`. -/
  act (x : C) {a : M} {b : N} (e : (P.obj (op a)).obj b) : (P.obj (op (x ⊙ₗ a))).obj (x ⊙ₗ b)
  act_map_left (x : C) {a a' : M} (f : a' ⟶ a) {b : N} (e : (P.obj (op a)).obj b) :
    act x ((P.map f.op).app b e) = (P.map (x ⊴ₗ f).op).app (x ⊙ₗ b) (act x e)
  act_map_right (x : C) {a : M} {b b' : N} (g : b ⟶ b') (e : (P.obj (op a)).obj b) :
    act x ((P.obj (op a)).map g e) = (P.obj (op (x ⊙ₗ a))).map (x ⊴ₗ g) (act x e)
  act_slide {x y : C} (h : x ⟶ y) {a : M} {b : N} (e : (P.obj (op a)).obj b) :
    (P.obj (op (x ⊙ₗ a))).map (h ⊵ₗ b) (act x e) = (P.map (h ⊵ₗ a).op).app (y ⊙ₗ b) (act y e)
  act_tensor (x y : C) {a : M} {b : N} (e : (P.obj (op a)).obj b) :
    (P.obj (op ((x ⊗ y) ⊙ₗ a))).map (αₗ x y b).hom (act (x ⊗ y) e) =
      (P.map (αₗ x y a).hom.op).app (x ⊙ₗ y ⊙ₗ b) (act x (act y e))
  act_unit {a : M} {b : N} (e : (P.obj (op a)).obj b) :
    (P.obj (op (𝟙_ C ⊙ₗ a))).map (λₗ b).hom (act (𝟙_ C) e) = (P.map (λₗ a).hom.op).app b e

end Published2
