import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# Path projections of the tensor powers of the vector comodule

The Hecke algebra on `m` strands acts on the `m`-th tensor power of the vector comodule of
`O_q(SL_N)`.  The path idempotents act by projections, whose images are the simple summands at
generic parameters.

## Main definition

* `Published2.OqSL.pathProjection q N T`: the projection of a standard tableau `T`.
-/

universe u

open CategoryTheory QuantumGroup.OqSL

namespace Published2.OqSL

variable {k : Type u} [Field k]

/-- The **path projection** of a standard tableau `T` with `m` entries: the endomorphism of the
`m`-th tensor power of the vector comodule `V` of `O_q(SL_N)` by which the path idempotent of `T`
acts.  The generators of the Hecke algebra act by `q` times the R-matrix of `V` on two neighbouring
factors, with the eigenvalues `q ^ 2` and `-1`.  Only diagrams with at most `N` rows occur in this
action, so each factor of the idempotent separates the cells in the first `N` rows that could have
been added; this makes sense at a root of unity, too, for the paths in the alcove.

See more: andersen-ueno-rt-from-cft p.20
Convention: the source has the idempotent itself, in the quotient of the Hecke algebra that acts; the tensor power is written in its basis of words, the tensors of basis vectors of `V`; a denominator `0`, which occurs neither at generic `q` nor for paths in the alcove, has the inverse `0`. -/
noncomputable def pathProjection (q : kˣ) (N : ℕ) {m : ℕ} (T : YoungDiagram.Std m) :
    End (wordComodule q N m) :=
  heckeEnd q N m (HeckeAlgebraB.ContentRep.stdElt (q ^ 2) N m T)

end Published2.OqSL
