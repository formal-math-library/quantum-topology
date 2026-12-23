/-
The carrier of a cell of a cellular subdivision.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.CWComplex.HybridSubdivision

/-!
# The carrier of a cell of a cellular subdivision

Let `cw'` be a cellular subdivision of a CW structure `cw` on a space `X`: every open cell of
`cw'` lies in an open cell of `cw`.  The open cells of `cw` are disjoint, so it lies in exactly
one of them.  This cell of `cw` is the *carrier* of the cell of `cw'`.

## Main definitions

* `Published2.CellularSubdivision.carrier h c'`: the carrier of the cell `c'`.
-/

open Topology Topology.CWComplex

namespace Published2.CellularSubdivision

/-- The carrier of a cell `c'` of a cellular subdivision `cw'` of the CW structure `cw` on the
space `X`: the cell of `cw` whose open cell contains the open cell `c'`.

See more: standard textbooks
Convention: the cell is chosen from the definition of a cellular subdivision; it is unique, since the open cells of a CW structure are non-empty and pairwise disjoint. -/
noncomputable def carrier {X : Type*} [TopologicalSpace X] {cw' cw : CWComplex (Set.univ : Set X)}
    (h : IsSubdivision cw' cw) (c' : Σ n, cw'.cell n) : Σ n, cw.cell n :=
  subdivisionParent cw' cw h c'

end Published2.CellularSubdivision
