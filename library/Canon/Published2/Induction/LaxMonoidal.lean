/-
The algebra of functions on a finite group in an equivariantization.
-/
import Canon.Lemmas.Links2.Induction.Tensor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The algebra of functions on a group in an equivariantization

Let a finite group `G` act on an additive monoidal category `C` by monoidal functors `T_g`. The
induction functor `Ind X = ⨁ T_g X` from `C` to the equivariantization `C^G` is lax monoidal. So it
takes algebras to algebras, and the unit object to the algebra `Fun(G)` of functions on `G`.

## Main definitions

* `Published2.Induction.functionAlgebra T`: the algebra of functions on `G` in `C^G`.
-/

noncomputable section

namespace Published2.Induction

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C)

/-- The *algebra of functions* `Fun(G)` on the finite group `G` in the equivariantization `C^G` of a
monoidal category `C` with an action of `G`: the induced object `Ind 𝟙` of the unit object, the sum of
the objects `T_g 𝟙 ≅ 𝟙` over `G`, on which `G` acts by permuting the summands, with the product
`Ind 𝟙 ⊗ Ind 𝟙 ⟶ Ind (𝟙 ⊗ 𝟙) ≅ Ind 𝟙` of functions.

See more: dgno-braided-fusion-i p.54 ; dgno-braided-fusion-i p.35
Convention: `G` acts by left translations; `C` is any additive monoidal category. -/
def functionAlgebra : Mon (Equivariant T) :=
  (toEquivariant T).mapMon.obj (Mon.trivial C)

end Published2.Induction
