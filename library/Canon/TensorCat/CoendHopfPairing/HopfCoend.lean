import Canon.TensorCat.CoendComul
import Canon.TensorCat.ThreeModular
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# The Hopf algebra structure of the coend

The coend `F = ∫ X ⊗ X∨` of a braided category with duals is a Hopf algebra in this category, by the
operations that its universal property gives.

## Main definitions

* `TensorCat.IsHopfCoend F i`: the Hopf algebra `F` with the morphisms `i` is the coend.
* `TensorCat.IsTwoSidedCointegral Δ u l`: the form `l` is a cointegral.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Hopf algebra `F` with the morphisms `i_X : X ⊗ X∨ ⟶ F` is **the coend `∫^X X ⊗ X∨` with its
Hopf algebra structure**: its coproduct, its counit and its product are those of the coend. They
determine its unit and its antipode.

See more: rggpr-3-dimensional-tqfts p.12
See more: lyubashenko-invariants-mcg p.6
Convention: the coend is that of `X ⊗ X∨` with `X∨ = ᘁX`, as on the second page; the source of the first has `X* ⊗ X`. -/
structure IsHopfCoend [BraidedCategory C] [LeftRigidCategory C] (F : C) [HopfObj F]
    (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) : Prop where
  /-- The object `F` is the coend, and its coproduct is that of the coend. -/
  isCoendComul : IsCoendComul (𝟭 C) F i ComonObj.comul
  /-- The counit is that of the coend. -/
  isCoendCounit : IsCoendCounit (𝟭 C) F i ComonObj.counit
  /-- The product is that of the coend. -/
  isDualCoendMul : IsDualCoendMul (𝟭 C) isCoendComul.1 MonObj.mul

/-- The form `l : H ⟶ 𝟙` is a **two-sided cointegral** of the object `H` with the coproduct
`Δ : H ⟶ H ⊗ H` and the unit `u : 𝟙 ⟶ H`: `(l ⊗ H) ∘ Δ = u ∘ l = (H ⊗ l) ∘ Δ`, with the unit
isomorphisms `𝟙 ⊗ H ≅ H` and `H ⊗ 𝟙 ≅ H`.

See more: rggpr-3-dimensional-tqfts p.13
Convention: the algebra and coalgebra laws of `H` are not asked, and the zero morphism, where there is one, is a cointegral. -/
def IsTwoSidedCointegral {H : C} (Δ : H ⟶ H ⊗ H) (u : 𝟙_ C ⟶ H) (l : H ⟶ 𝟙_ C) : Prop :=
  Δ ≫ l ▷ H ≫ (λ_ H).hom = l ≫ u ∧ Δ ≫ H ◁ l ≫ (ρ_ H).hom = l ≫ u

end TensorCat
