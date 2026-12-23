/-
Maps of pairs of spaces.
-/
import Canon.AlgebraicTopology.Manifold.PoincareDuality

/-!
# Maps of pairs

A map of pairs `(X, A) → (Y, B)` is a continuous map `X → Y` that carries the subspace `A` into the
subspace `B`.  The pair `(X, A)` is `TopCat.pair X A`, the inclusion of `A` in `X`.

## Main definitions

* `Published2.LocalHomology.pairMap f h`: the map of pairs given by `f` when `f(A) ⊆ B`.
-/

universe u

open CategoryTheory TopCat

noncomputable section

namespace Published2.LocalHomology

/-- The **map of pairs** `(X, A) → (Y, B)` given by a continuous map `f : X → Y` that carries the
subspace `A` into the subspace `B`.  For `A = X ∖ K` and `B = Y ∖ L` the condition says that
`f⁻¹(L) ⊆ K`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.31.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §43.5, Definition before Lemma 43.13 -/
def pairMap {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (h : Set.MapsTo f A B) :
    pair X A ⟶ pair Y B :=
  Arrow.homMk (ofHom ⟨h.restrict f A B, f.hom.continuous.restrict h⟩) f rfl

end Published2.LocalHomology
