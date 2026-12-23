/-
Bimodule categories: a category with a left action of one monoidal category and a right
action of another, made to commute by a middle associator.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Bimodule categories

Mathlib has left and right actions of a monoidal category on a category
(`MonoidalLeftAction`, `MonoidalRightAction`). A bimodule category is a category `M` with a
left action of `C` and a right action of `D`, together with a natural isomorphism
`(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` that is compatible with the associators and unitors of
both actions.

* `TensorCat.BimoduleCategory C D M`: the middle associator and its coherence laws.
* The regular bimodule: a monoidal category is a bimodule category over itself.

The notion is the one of Etingof, Gelaki, Nikshych and Ostrik for monoidal categories.  For
linear monoidal categories acting on a linear category, linearity of the two actions is a
further condition on the action functors, as in `TensorCat.FinBimodCat`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

universe v u

/-- A bimodule category structure on `M`, for a monoidal category `C` acting on the left
and a monoidal category `D` acting on the right: an isomorphism
`(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`, natural in the three variables, such that
* the two ways from `((c ⊗ c') ⊙ₗ m) ⊙ᵣ d` to `c ⊙ₗ (c' ⊙ₗ (m ⊙ᵣ d))` agree,
* the two ways from `(c ⊙ₗ m) ⊙ᵣ (d ⊗ d')` to `c ⊙ₗ ((m ⊙ᵣ d) ⊙ᵣ d')` agree,
* it is compatible with the unit isomorphism of the left action and with that of the
  right action.

As in Etingof, Gelaki, Nikshych and Ostrik, Definition 7.1.7, `C` and `D` are monoidal
categories and nothing linear is assumed.

Convention: the two unit compatibilities are fields, though they follow from the two pentagons.

See more: egno-tensor-categories p.150 -/
class BimoduleCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (D : Type u) [Category.{v} D] [MonoidalCategory D]
    (M : Type u) [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M] where
  /-- The middle associator `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`. -/
  middleAssocIso (c : C) (m : M) (d : D) : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)
  middleAssocIso_hom_naturality {c c' : C} {m m' : M} {d d' : D}
      (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d') :
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (middleAssocIso c' m' d').hom =
        (middleAssocIso c m d).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h))
  pentagon_left (c c' : C) (m : M) (d : D) :
      ((αₗ c c' m).hom ⊵ᵣ d) ≫ (middleAssocIso c (c' ⊙ₗ m) d).hom ≫
          (c ⊴ₗ (middleAssocIso c' m d).hom) =
        (middleAssocIso (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom
  pentagon_right (c : C) (m : M) (d d' : D) :
      (middleAssocIso c m (d ⊗ d')).hom ≫ (c ⊴ₗ (αᵣ m d d').hom) =
        (αᵣ (c ⊙ₗ m) d d').hom ≫ ((middleAssocIso c m d).hom ⊵ᵣ d') ≫
          (middleAssocIso c (m ⊙ᵣ d) d').hom
  triangle_left (m : M) (d : D) :
      (middleAssocIso (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom = (λₗ m).hom ⊵ᵣ d
  triangle_right (c : C) (m : M) :
      (middleAssocIso c m (𝟙_ D)).hom ≫ (c ⊴ₗ (ρᵣ m).hom) = (ρᵣ (c ⊙ₗ m)).hom

/-- A monoidal category is a bimodule category over itself: both actions are the tensor
product and the middle associator is the associator. -/
instance regularBimoduleCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    BimoduleCategory C C C where
  middleAssocIso c m d := α_ c m d
  middleAssocIso_hom_naturality f g h := by simp
  pentagon_left c c' m d := by simp
  pentagon_right c m d d' := by simp
  triangle_left m d := by simp
  triangle_right c m := by simp

end TensorCat
