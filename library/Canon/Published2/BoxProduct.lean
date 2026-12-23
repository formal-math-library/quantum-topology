import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The box product of simplicial sets

The box product, or external product, of `n` simplicial sets is an n-uple simplicial set: a functor
to sets from the opposite of the n-fold power of the simplex category. A subcomplex of each factor
cuts out the sides of the box product, such as the boundary of a box of simplices.

## Main definitions

* `Published2.BoxProduct.boxProduct Y`: the box product `Y₁ ⊠ ⋯ ⊠ Yₙ`.
* `Published2.BoxProduct.sides A`: the part of it with a coordinate in one of the subcomplexes.
-/

universe u

open CategoryTheory Opposite

namespace Published2.BoxProduct

variable {n : ℕ}

/-- The box product `Y₁ ⊠ ⋯ ⊠ Yₙ` of a family of simplicial sets: the n-uple simplicial set whose
set at the multi-index `(k₁, …, kₙ)` is the product of the sets of `kᵢ`-simplices of `Yᵢ`. An
n-tuple of simplicial operators acts on each coordinate by its own entry.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.95.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2 (box product A□B and
the map u□′v); Stevenson, Covariant model structures and simplicial localization,
arXiv:1512.04815 -/
def boxProduct (Y : Fin n → SSet.{u}) : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj k := ∀ i, (Y i).obj (op (k.unop i))
  map f := ↾fun y i => (Y i).map (f.unop i).op (y i)

/-- The sides of a box product that a subcomplex `Aᵢ` of each factor `Yᵢ` cuts out: the union over
`i` of the box products `Y₁ ⊠ ⋯ ⊠ Aᵢ ⊠ ⋯ ⊠ Yₙ`, which consists of the families with at least one
coordinate in the subcomplex of its factor.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.95.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2 (box product A□B and
the map u□′v); Stevenson, Covariant model structures and simplicial localization,
arXiv:1512.04815 -/
def sides {Y : Fin n → SSet.{u}} (A : ∀ i, (Y i).Subcomplex) : Subfunctor (boxProduct Y) where
  obj k := {y | ∃ i, y i ∈ (A i).obj (op (k.unop i))}
  map f := fun _ ⟨i, hi⟩ => ⟨i, (A i).map (f.unop i).op hi⟩

end Published2.BoxProduct
