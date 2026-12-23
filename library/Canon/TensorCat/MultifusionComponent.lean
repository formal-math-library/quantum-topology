/-
The component categories of a multifusion category.
-/
import Canon.TensorCat.UnitComponent
import Canon.TensorCat.Basic

/-!
# The component categories of a multifusion category

The unit object of a multifusion category `C` is a direct sum of simple objects `𝟙_i`, its
components. Every simple object `X` of `C` has exactly one component `𝟙_i` with `𝟙_i ⊗ X ≠ 0`
and exactly one component `𝟙_j` with `X ⊗ 𝟙_j ≠ 0`. The component category `C_ij` is the full
subcategory of `C` whose simple objects are the simple objects with these two components; `C` is
the direct sum of the categories `C_ij`, the tensor product maps `C_ij × C_jl` to `C_il`, and
the diagonal ones `C_ii` are fusion categories.

* `TensorCat.componentCategory k c d`: the objects of the component category `C_ij` for the
  components `c = 𝟙_i` and `d = 𝟙_j` of the unit object.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- The component category `C_ij` of a multifusion category `C` over a field `k`, for two
components `c = 𝟙_i` and `d = 𝟙_j` of the unit object of `C`: the full subcategory of `C` on
the objects `X` such that every simple object `S` with a morphism to `X` that is not zero
satisfies `𝟙_i ⊗ S ≠ 0` and `S ⊗ 𝟙_j ≠ 0`.

A simple object `S` lies in `C_ij` exactly when `𝟙_i ⊗ S ≠ 0` and `S ⊗ 𝟙_j ≠ 0`, and the
objects of `C_ij` are the direct sums of finitely many such simple objects: `C_ij` is the
abelian full subcategory of `C` with these simple objects.

Convention: the components of the unit object are the terms of `UnitComponent C`, which in a multifusion category are its simple direct summands with their inclusions and projections; the first component acts from the left, and `C_ij` is given by its objects, so that the category is `(componentCategory k c d).FullSubcategory` with Mathlib's structure on a full subcategory.

See more: standard; egno-tensor-categories p.86 -/
def componentCategory (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsMultifusion k C] (c d : UnitComponent C) :
    ObjectProperty C :=
  fun X => ∀ (S : C) (f : S ⟶ X), Simple S → f ≠ 0 →
    ¬ IsZero (c.obj ⊗ S) ∧ ¬ IsZero (S ⊗ d.obj)

end TensorCat
