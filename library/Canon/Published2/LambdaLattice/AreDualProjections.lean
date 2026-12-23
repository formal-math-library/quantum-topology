/-
Duality of the vertices of the principal graphs of a λ-lattice.
-/
import Canon.LambdaLattice.PrincipalGraph
import Canon.Lemmas.Links2.LambdaLattice.IterateTwoShift
import Canon.Published2.LambdaLattice.Reflection

/-!
# Duality of the vertices of the principal graphs

The vertices of depth `k` of the two principal graphs of a subfactor stand for irreducible
bimodules, and each bimodule has a dual, its contragredient. In terms of the λ-lattice a vertex is a
class of minimal projections of `A 0 k`, or of `A 1 (k + 1)` for the dual principal graph. This file
says when two projections stand for dual bimodules.

## Main definition

* `Published2.LambdaLattice.AreDualProjections L hL p q`.
-/

namespace Published2.LambdaLattice

open _root_.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A projection `p` in `A 0 k` and an element `q` of `A i (i + k)`, where `i` is `0` for even `k`
and `1` for odd `k`, are **dual** if the reflection of `p` and the image of `q` under the 2-shift,
applied `(k - i) / 2` times, are equivalent projections in `A k (2 k)`. Then the bimodules that `p`
and `q` cut out are contragredient to one another. In diagrams, `q` is equivalent to `p` turned by
half a turn.

See more: amp-classification-subfactors-index p.7
See more: jones-morrison-snyder-index-5 p.7
Original citation: Bisch, Bimodules, higher relative commutants and the fusion algebra associated to a subfactor.
See more: standard notion (Chen, Standard λ-lattices, rigid C-star tensor categories, and (bi)modules,
arXiv:2009.09273, Section 1.3, Definition 1.3.2 (after Bisch, 1997))
Convention: an irreducible bimodule is given by a minimal projection of the λ-lattice, up to equivalence; the sources take duals of bimodules. -/
def AreDualProjections (L : LambdaLattice 𝔄) (hL : L.IsStandard) {k : ℕ} (p : L.alg 0 k)
    (q : L.alg (k % 2) (k % 2 + k)) : Prop :=
  IsStarProjection p ∧ ProjectionEquiv (L.alg k (2 * k)) (reflection L hL k p).unop
    (iterateTwoShift L.toCommutingSquareLattice (Nat.le_add_right (k % 2) k) (k / 2) ⟨q, q.2⟩)

end Published2.LambdaLattice
