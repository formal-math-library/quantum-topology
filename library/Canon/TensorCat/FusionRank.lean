/-
The rank of a fusion category.
-/
import Canon.TensorCat.Simples

/-!
# The rank of a fusion category

`TensorCat.fusionRank k C` is the number of isomorphism classes of simple objects of a fusion
category `C` over `k`. It is `TensorCat.rank C`, the count that is defined for every category
with zero morphisms, taken for the categories of which the source speaks; there the set of
classes is finite, so that the convention of `TensorCat.rank` for infinite sets plays no part.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The rank of a fusion category `C` over a field `k`: the number of isomorphism classes of
simple objects of `C`. The rank of a modular tensor category is the rank of the fusion
category that underlies it.

The field `k` is arbitrary; the source takes it algebraically closed of characteristic zero.

See more: rowell-stong-wang-classification-mtc p.1
See more: rowell-wang-math-tqc p.38 -/
noncomputable def fusionRank (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] : ℕ :=
  rank C

end TensorCat
