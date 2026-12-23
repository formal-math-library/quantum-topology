/-
Braided fusion categories.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided fusion categories

A braided fusion category over a field `k` is a fusion category over `k` together with a
chosen braiding: isomorphisms `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X`, natural in both objects, that
satisfy the two hexagon axioms.

* `TensorCat.BraidedFusionCategory k C`: the structure of a braided fusion category over `k`
  on a `k`-linear monoidal category `C`. It consists of the fact that `C` is a fusion
  category, `TensorCat.IsFusion k C`, and of the braiding, Mathlib's `BraidedCategory C`.

One fusion category may carry several braidings, and then several such structures: the
representations of the group with two elements carry the exchange of factors and the exchange
with the Koszul sign.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The structure of a braided fusion category over the field `k` on a `k`-linear monoidal
category `C`: the category `C` is a fusion category over `k` (it is rigid and semisimple, its
spaces of morphisms are finite-dimensional, it has finitely many simple objects up to
isomorphism and its unit object is simple), and a braiding on it is chosen, a family of
isomorphisms `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X` that is natural in `X` and in `Y` and satisfies the
two hexagon axioms.

Convention: the `k`-linear monoidal category is given, and the structure adds to it the property of being a fusion category and the braiding, which is Mathlib's `BraidedCategory`; `k` may be any field (the source: algebraically closed of characteristic zero).

See more: dgno-braided-fusion-i p.2
See more: rowell-wang-math-tqc p.12 -/
structure BraidedFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] where
  /-- The category is a fusion category over `k`. -/
  isFusion : IsFusion k C
  /-- The chosen braiding. -/
  braiding : BraidedCategory C

end TensorCat
