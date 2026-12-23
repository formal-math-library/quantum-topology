import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Published.Hecke.JucysMurphy

/-!
# Path idempotents in the Hecke algebra of type A

A standard tableau is a path in Young's lattice: its first `k` entries fill a Young diagram, for
every `k`.  Its path idempotent is the projection to the common eigenspace of the Murphy operators
for the contents of its entries.  The eigenvalues that are possible at a step belong to the cells
that can be added to the diagram, and the projection is obtained from the Murphy operator by
interpolation.

## Main definition

* `Published2.HeckeSeminormal.pathIdempotent t V`: the path idempotent of the tableau `V`.
-/

namespace Published2.HeckeSeminormal

open HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R]

/-- The **path idempotent** `p_V` of a standard tableau `V` with `n` entries, in the Hecke algebra
on `n` strands.  It is the path idempotent of the tableau without its last entry, times the value at
the Murphy operator of the last strand of the Lagrange polynomial that is `1` at the quantum integer
`[c]` of the content of the last entry, and `0` at those of the contents of all other cells that
could have been added.  As `n` cells fill at most `n` rows, each cell that can be added to them lies
in one of the first `n + 1` rows.

See more: blanchet-hecke-algebras-modular p.8
See more: standard notion (G. E. Murphy, The representations of Hecke algebras of type A_n, J. Algebra 173, 1995)
See more: andersen-ueno-rt-from-cft p.20
Convention: it is obtained by interpolation at the Murphy operators, in place of the products of Young idempotents of the first source; it lies in the Hecke algebra with `T i ^ 2 = (t - 1) T i + t`; the inverse of a difference of quantum integers that is no unit counts as `0`; for the idempotents of paths in an alcove at a root of unity, which live in a quotient, see `Published2.OqSL.pathProjection`. -/
noncomputable def pathIdempotent (t : Rˣ) :
    ∀ {n : ℕ}, YoungDiagram.Std n → HeckeAlgebraB R ((t : R) - 1) t n
  | 0, _ => 1
  | n + 1, V =>
    incl _ _ n.le_succ (pathIdempotent t V.trunc) *
      Polynomial.aeval (Published.Hecke.jucysMurphy ((t : R) - 1) (t : R) (Fin.last n))
        (lagPoly t (n + 1) V.trunc.shape (V.content (Fin.last n)))

end Published2.HeckeSeminormal
