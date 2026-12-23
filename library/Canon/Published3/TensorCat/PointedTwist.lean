/-
The twist of a pointed braided fusion category.
-/
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# The twist of graded vector spaces

The vector spaces graded by an abelian group `G` are braided by the scalars `c(g, h)` of an abelian
3-cocycle, for example by a bicharacter.  The quadratic form `q(g) = c(g, g)` is the twist.

## Main definitions

* `Published3.pointedTwist ζ`: the twist of the graded vector spaces with the braiding of `ζ`.
-/

universe u v

namespace Published3

open CategoryTheory groupCohomology

/-- The **twist of the pointed braided category** `C(G, q)`. The category is given as the vector
spaces graded by the abelian group `G`, with the associativity `ω` and the braiding `c` of an
abelian 3-cocycle `ζ = (ω, c)`, and its quadratic form is `q(g) = c(g, g)`. The twist multiplies the
vectors of degree `g` by `q(g)`.

See more: dgno-braided-fusion-i p.18
Convention: any commutative ring of scalars and any abelian group `G`; for a bicharacter `c` the abelian 3-cocycle is `(1, c)`. -/
def pointedTwist {k : Type u} [CommRing k] {G : Type v} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) :
    𝟭 (TensorCat.VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≅ 𝟭 _ :=
  TensorCat.VecG.twist ζ

end Published3
