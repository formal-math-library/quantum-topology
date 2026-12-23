import Canon.TensorCat.Unitary

/-!
# Orthonormal families of morphisms in a dagger category

In a unitary fusion category the multiplicity space of an object `Y` over a simple object `S`,
the space of morphisms `S ⟶ Y`, has the inner product with `u ≫ v† = ⟨v, u⟩ • 𝟙 S`.

## Main definitions

* `TensorCat.IsOrthonormalFamily v`: a family of morphisms `S ⟶ Y` is orthonormal for this
  inner product.
-/

universe v u w

namespace TensorCat

open CategoryTheory DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A family `v` of morphisms `S ⟶ Y` of a dagger category is orthonormal: `v i ≫ (v j)†` is the
identity of `S` for `i = j` and zero otherwise. For a simple `S` of a unitary fusion category
this is orthonormality for the inner product of the multiplicity space `Hom(S, Y)` given by the
dagger.

See more: standard textbooks
Convention: the inner product is read off by `u ≫ v† = ⟨v, u⟩ • 𝟙 S`; for an object `S` that is not simple the same equations define the family. -/
def IsOrthonormalFamily {S Y : C} {ι : Type w} [DecidableEq ι] (v : ι → (S ⟶ Y)) : Prop :=
  ∀ i j, v i ≫ dagger (v j) = if i = j then 𝟙 S else 0

end TensorCat
