import Canon.Lemmas.Links3.TensorCat.BosonAlgebra
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The algebra of a boson

For a boson `z` of dimension one, whose braiding with itself is the identity, the object `𝟙 ⊕ z` is
a commutative algebra. To condense the boson is to pass to the modules over this algebra.

## Main definition

* `Published3.bosonAlgebra hz e`: the commutative algebra `𝟙 ⊕ z`.
-/

namespace Published3

open CategoryTheory MonoidalCategory Limits

/-- **The algebra of a boson** `z`: the object `𝟙 ⊕ z` with the unit `𝟙` and the multiplication
`Published3.bosonMul e`, a commutative algebra, for an object `z` of order two whose braiding with
itself is the identity. To condense the boson is to pass to the modules over this algebra.

See more: kirillov-modular-categories-orbifold p.9
See more: kirillov-ostrik-ade p.30
See more: standard notion (the extension by a simple current of order two)
Convention: the case of a group of order two of the simple current extensions of the first source; `z` is any object with trivial self-braiding, in place of the object `δ` of the second one; the isomorphism `e : z ⊗ z ≅ 𝟙` is chosen, and its multiple by a square gives an isomorphic algebra. -/
noncomputable def bosonAlgebra {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [HasBinaryBiproducts C] [MonoidalPreadditive C] [BraidedCategory C] {z : C}
    (hz : (β_ z z).hom = 𝟙 (z ⊗ z)) (e : z ⊗ z ≅ 𝟙_ C) : CommMon C :=
  letI : MonObj (𝟙_ C ⊞ z) :=
    { one := biprod.inl
      mul := bosonMul e
      one_mul := inl_whiskerRight_bosonMul e
      mul_one := whiskerLeft_inl_bosonMul e
      mul_assoc := bosonMul_assoc e (assoc_of_braiding hz e) }
  { X := 𝟙_ C ⊞ z
    comm := ⟨braiding_comp_bosonMul hz e⟩ }

end Published3
