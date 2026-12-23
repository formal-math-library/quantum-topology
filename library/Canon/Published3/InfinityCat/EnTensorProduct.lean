/-
Tensor products in an E_n-monoidal infinity-category given by a diagram.
-/
import Canon.Published3.InfinityCat.EnMonoidalDiagram

/-!
# Tensor products in an `E_n`-monoidal infinity-category

Let `X` be an `E_n`-monoidal infinity-category, given as a diagram on the `n`-fold simplex category,
and let `A` be its underlying infinity-category, the value at `([1], …, [1])`.  An object of the
value at `([i₁], …, [iₙ])` is a grid of `i₁ ⋯ iₙ` objects of `A`, and its restriction to the outer
edges `{0, i₁}, …, {0, iₙ}` is their tensor product.  With one interval of length two and all others
of length one this is the tensor product of two objects in the direction of that interval.

The tensor product of a monoidal infinity-category that is given by a coCartesian fibration is
`InfinityCat.IsMonoidalProduct`.

## Main definitions

* `Published3.EnMonoidalDiagram.IsTensorProduct`: the tensor products of a grid.
* `Published3.EnMonoidalDiagram.IsBinaryTensorProduct`: the tensor products of two objects in one
  of the `n` directions.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published3.EnMonoidalDiagram

variable {n : ℕ} (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) {K : SSet.{u}}

/-- Let `f` be a grid of functors from `K` to the underlying infinity-category `A` of `X`: one
functor for each cell of `I = ([i₁], …, [iₙ])`, that is for each choice of an interval `{j, j + 1}`
in every `[iₖ]`.  The functor `g` from `K` to `A` is a **tensor product of the grid** `f` if there
is a functor from `K` to `X I` whose restriction to each cell is equivalent to the member of `f`
there, and whose restriction to the outer edges `{0, iₖ}` is equivalent to `g`.

See more: standard textbooks
Convention: this is a relation, because a tensor product is determined up to equivalence only. It is defined for every diagram `X` and has this meaning for the `Eₙ`-monoidal infinity-categories (`IsEnMonoidalDiagram`). If `K` is a point, then `f` is a grid of objects and `g` is an object. A tensor product of the empty grid, where some `iₖ` is zero, is a unit. -/
def IsTensorProduct (I : Fin n → SimplexCategory)
    (f : InfinityCat.DeltaN.Cell I → (K ⟶ X.obj (op fun _ => ⦋1⦌)))
    (g : K ⟶ X.obj (op fun _ => ⦋1⦌)) : Prop :=
  ∃ F : K ⟶ X.obj (op I),
    (∀ c, InfinityCat.AreNaturallyEquivalent
      (F ≫ X.map (Quiver.Hom.op fun k => SimplexCategory.mkOfSucc (c k))) (f c)) ∧
    InfinityCat.AreNaturallyEquivalent
      (F ≫ X.map (Quiver.Hom.op fun k => SimplexCategory.diag (I k).len)) g

/-- The functor `g` from `K` to the underlying infinity-category of `X` is a **tensor product of `x`
and `y` in the direction `i`**, with `x` on the left: it is a tensor product of the grid of two
cells, side by side in the direction `i`, with `x` at the first cell and `y` at the second.

See more: gaitsgory-rozenblyum-vol1 p.72
Convention: this is a relation, because a tensor product is determined up to equivalence only. It is defined for every diagram `X` and has this meaning for the `Eₙ`-monoidal infinity-categories (`IsEnMonoidalDiagram`). The source has `n = 1`, and its functor `A × A → A` is the tensor product of the two projections. -/
def IsBinaryTensorProduct (i : Fin n) (x y g : K ⟶ X.obj (op fun _ => ⦋1⦌)) : Prop :=
  IsTensorProduct X (Function.update (fun _ => ⦋1⦌) i ⦋2⦌)
    (fun c => if (c i : ℕ) = 0 then x else y) g

end Published3.EnMonoidalDiagram
