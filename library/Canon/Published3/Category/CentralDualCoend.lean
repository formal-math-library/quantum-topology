/-
The coend of `b ⊗ b*` as a half-braided algebra.
-/
import Canon.Published3.Category.DualCoendSlide
import Canon.TensorCat.CoendAntipode
import Canon.TensorCat.DrinfeldCenter

/-!
# The coend of `b ⊗ b*` as a half-braided algebra

The coend `L = ∫^b b ⊗ b*` of a braided rigid category is an algebra.  It has a canonical
half-braiding, which moves an object `x` past `L` through the components `i_{x ⊗ b}`.

## Main definition

* `Published3.IsCentralDualCoend Z i u m`: the object `Z` of the Drinfeld centre is the coend with
  its unit `u`, its multiplication `m` and its canonical half-braiding.
-/

namespace Published3

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.DrinfeldCenter

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- The object `Z` of the Drinfeld centre of a braided category `C`, with the morphisms
`i_b : b ⊗ b* ⟶ Z`, `u : 𝟙 ⟶ Z` and `m : Z ⊗ Z ⟶ Z` of `C`, is the coend `L = ∫^b b ⊗ b*` as a
**half-braided algebra**:

* the underlying object of `Z` is the coend, with the components `i_b`;
* the unit `u` is `i_𝟙`, read on `𝟙 ≅ 𝟙 ⊗ 𝟙*`;
* the multiplication `m` is on the components `i_b` and `i_c` the morphism `i_{b ⊗ c}` after the
  braiding of `b*` with `c ⊗ c*`;
* the half-braiding `λ_x : x ⊗ L ⟶ L ⊗ x` is on the component `i_b` the morphism
  `x ⊗ (b ⊗ b*) ⟶ L ⊗ x` through `x* ⊗ x` and `i_{x ⊗ b}`.

Convention: an object of the library's Drinfeld centre carries isomorphisms `L ⊗ x ≅ x ⊗ L`; they are here the inverses of the `λ_x`; `C` is any braided monoidal category with left duals, in the source a braided fusion category.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.26 -/
structure IsCentralDualCoend (Z : TensorCat.DrinfeldCenter C)
    (i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ (forget C).obj Z) (u : 𝟙_ C ⟶ (forget C).obj Z)
    (m : (forget C).obj Z ⊗ (forget C).obj Z ⟶ (forget C).obj Z) : Prop where
  /-- The underlying object is the coend. -/
  isDualCoend : IsDualCoend (𝟭 C) ((forget C).obj Z) i
  /-- The unit is the component at the unit object. -/
  unit_eq : u = coendUnit (𝟭 C) i
  /-- The multiplication on the components. -/
  isDualCoendMul : IsDualCoendMul (𝟭 C) isDualCoend m
  /-- The half-braiding on the component at `b`. -/
  comp_halfBraiding_inv (x b : C) :
    x ◁ i b ≫ (halfBraiding Z x).inv = dualCoendSlide i x b

end Published3
