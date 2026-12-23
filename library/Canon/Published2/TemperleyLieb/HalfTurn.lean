/-
The half turn of Temperley–Lieb diagrams and of their linear combinations.
-/
import Canon.Lemmas.TemperleyLieb.Rainbow

/-!
# The half turn of a Temperley–Lieb diagram

A diagram in a strip with `m` points on the bottom edge and `n` points on the top edge, turned in
the plane by 180 degrees, is a diagram with `n` points on the bottom edge and `m` points on the
top edge.  This is the duality of the Temperley–Lieb category.

## Main definitions

* `Published2.TemperleyLieb.halfTurn D`: the half turn of the diagram `D`.
* `Published2.TemperleyLieb.halfTurnLin`: the half turn of a linear combination of diagrams, that
  is the dual of a morphism of the Temperley–Lieb category.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

variable {m n : ℕ}

/-- The half turn of a Temperley–Lieb diagram: the diagram turned in the plane by 180 degrees.  The
`i`-th bottom point from the left becomes the `i`-th top point from the right, the `j`-th top point
from the left becomes the `j`-th bottom point from the right, and two points are joined after the
turn when they were joined before it.

See more: snyder-tingley-half-twist p.7 -/
def halfTurn (D : Diagram m n) : Diagram n m :=
  ⟨fun x => (D.1 (x.swap.map Fin.rev Fin.rev)).swap.map Fin.rev Fin.rev, D.2.rotPartner⟩

/-- The half turn of a linear combination of Temperley–Lieb diagrams, with coefficients in a
commutative ring `k`: every diagram is turned in the plane by 180 degrees and keeps its
coefficient.  It sends a morphism from `m` points to `n` points of the Temperley–Lieb category to
its dual, a morphism from `n` points to `m` points.

See more: snyder-tingley-half-twist p.7 -/
noncomputable def halfTurnLin {k : Type*} [CommRing k] :
    (Diagram m n →₀ k) →ₗ[k] (Diagram n m →₀ k) :=
  Finsupp.lmapDomain k k halfTurn

end Published2.TemperleyLieb
