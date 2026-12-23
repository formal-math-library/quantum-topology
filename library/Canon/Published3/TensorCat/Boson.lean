import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Bosons

A boson of a ribbon category is an object `z` that is its own inverse and has the trivial twist. If
it has dimension one, then the object `𝟙 ⊕ z` has a commutative multiplication.

## Main definitions

* `Published3.IsBoson θ z`: the object `z` is a boson for the twist `θ`.
* `Published3.bosonMul e`: the multiplication on `𝟙 ⊕ z` for an isomorphism `e : z ⊗ z ≅ 𝟙`.
-/

namespace Published3

open CategoryTheory MonoidalCategory Limits

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- An object `z` of a braided monoidal category with the twist `θ` is a **boson** when it is its
own inverse, that is, `z ⊗ z` is isomorphic to the unit object, and the twist of `z` is the
identity.

See more: gustafson-rowell-ruan-metaplectic-property-f p.3
Convention: the category is any braided one with a twist, a modular category in the source. -/
structure IsBoson [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (z : C) : Prop where
  /-- The automorphism `θ` is a twist. -/
  isTwist : TensorCat.IsTwist θ
  /-- The object is its own inverse. -/
  nonempty_iso : Nonempty (z ⊗ z ≅ 𝟙_ C)
  /-- The twist of the object is the identity. -/
  twist_eq : θ.hom.app z = 𝟙 z

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The **multiplication on `𝟙 ⊕ z`** that belongs to an isomorphism `e : z ⊗ z ≅ 𝟙`: the unit
object `𝟙` acts by the unitors, and two factors `z` are multiplied by `e`.

See more: kirillov-ostrik-ade p.30
Convention: `z` is any object with such an isomorphism, in place of the object `δ` of the source. -/
noncomputable def bosonMul {z : C} (e : z ⊗ z ≅ 𝟙_ C) :
    (𝟙_ C ⊞ z) ⊗ (𝟙_ C ⊞ z) ⟶ 𝟙_ C ⊞ z :=
  (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl +
    (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ z).hom ≫ biprod.inr +
    (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ z).hom ≫ biprod.inr +
    (biprod.snd ⊗ₘ biprod.snd) ≫ e.hom ≫ biprod.inl

end Published3
