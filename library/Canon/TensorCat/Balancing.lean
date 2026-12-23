/-
Balancings (twists) of braided monoidal categories, as structures.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Balancings of braided monoidal categories

A balancing, or twist, on a braided monoidal category is a natural isomorphism `θ` from the
identity functor to itself with `θ_{A ⊗ B} = (θ_A ⊗ θ_B) ∘ c_{B,A} ∘ c_{A,B}` and `θ_I = id`,
where `c` is the braiding.  A braided monoidal category with a balancing is a balanced braided
monoidal category.

`TensorCat.Balancing C` is the type of balancings on `C`.  The proposition
`TensorCat.IsTwist θ` asks the first of the two conditions of a given `θ`; the second follows
from it, and the tests identify the two notions.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- A balancing, also called a twist, on a braided monoidal category `C` with braiding `c`
and unit object `I`: a natural isomorphism `θ` from the identity functor of `C` to itself
such that
* `θ_{A ⊗ B} = (θ_A ⊗ θ_B) ∘ c_{B,A} ∘ c_{A,B}` for all objects `A`, `B`: first the braiding
  `c_{A,B}`, then the braiding `c_{B,A}`, then `θ_A ⊗ θ_B`;
* `θ_I = id_I`.

A balanced braided monoidal category is a braided monoidal category together with a
balancing.

Convention: `θ` is an isomorphism `𝟭 C ≅ 𝟭 C` of functors, with components `twist.hom.app A`; composites are written in diagrammatic order, `f ≫ g` for `g ∘ f`.

See more: bdsv-modular-categories-bordism p.16
See more: bzbj-integrating-quantum-groups p.23
See more: bzbj-quantum-character-varieties p.20
See more: bdsv-modular-categories-bordism p.16 -/
structure Balancing (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The twist `θ`, a natural isomorphism from the identity functor to itself. -/
  twist : 𝟭 C ≅ 𝟭 C
  /-- The twist of a tensor product: `θ_{A ⊗ B} = (θ_A ⊗ θ_B) ∘ c_{B,A} ∘ c_{A,B}`. -/
  twist_tensor (A B : C) :
    twist.hom.app (A ⊗ B) =
      (β_ A B).hom ≫ (β_ B A).hom ≫ (twist.hom.app A ⊗ₘ twist.hom.app B)
  /-- The twist of the unit object is the identity. -/
  twist_unit :
    twist.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)

end TensorCat
