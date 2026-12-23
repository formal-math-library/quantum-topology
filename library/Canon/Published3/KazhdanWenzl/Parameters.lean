import Canon.TensorCat.RSymbol
import Mathlib.Algebra.Field.Defs

/-!
# The parameters of a braided category of orthogonal or symplectic type

The tensor square of the generating object `X` of such a category is a sum of three simple objects:
`X_[2]`, `X_[1²]` and the unit object. After multiplication by a fourth root of unity, the braiding
of `X` with itself has eigenvalues `q`, `-q⁻¹` and `r⁻¹` on them.

## Main definition

* `Published3.TubaWenzl.HasParameters X Y Z q r γ`: the braiding of `X` with itself has the
  parameters `q`, `r`, with the fourth root of unity `γ`. The third parameter, the scalar `d(X)`, is
  `TubaWenzl.IsSelfDualityScalar`.
-/

universe w v u

namespace Published3.TubaWenzl

open CategoryTheory MonoidalCategory TensorCat

/-- The **parameters** `q`, `r` of the braiding `c` of `X` with itself, with the fourth root of
unity `γ`: the morphism `t = γ c` has the eigenvalues `q`, `-q⁻¹` and `r⁻¹` for the subobjects `Y`,
`Z` and `𝟙` of `X ⊗ X`. In a category of orthogonal or symplectic type `X` is the object of one box,
`Y = X_[2]` the object of two boxes in a row and `Z = X_[1²]` the object of two boxes in a column.

See more: tuba-wenzl-braided p.16
Convention: `X`, `Y`, `Z` are any objects of a braided linear category over a field; `Y` occurs in `X ⊗ X` when there is a nonzero morphism `Y ⟶ X ⊗ X`, and has the eigenvalue `a` when `f ≫ t = a • f` for all of these. -/
def HasParameters {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (X Y Z : C) (q r γ : k) : Prop :=
  γ ^ 4 = 1 ∧
    (Nontrivial (Y ⟶ X ⊗ X) ∧ γ • rSymbol k X X Y = q • LinearMap.id) ∧
    (Nontrivial (Z ⟶ X ⊗ X) ∧ γ • rSymbol k X X Z = -q⁻¹ • LinearMap.id) ∧
    Nontrivial (𝟙_ C ⟶ X ⊗ X) ∧ γ • rSymbol k X X (𝟙_ C) = r⁻¹ • LinearMap.id

end Published3.TubaWenzl
