import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Finite CW complexes

A CW complex is finite when its decomposition has only finitely many cells.  Mathlib expresses
this by the class `Topology.RelCWComplex.Finite`, which asks for finitely many cells in each
dimension and no cells in large dimensions; here the condition is stated on the set of all
cells.

## Main definition

* `Topology.CWComplex.IsFinite C`: the CW complex `C` has only finitely many cells.
-/

namespace Topology.CWComplex

open RelCWComplex

variable {X : Type*} [TopologicalSpace X]

/-- A CW complex `C` is finite when it has only finitely many cells: the cells of `C` of all
dimensions, taken together, form a finite set.

See more: standard textbooks
Convention: a CW complex is a subset `C` of an ambient space `X` with Mathlib's structure
`Topology.CWComplex C`, whose cells of dimension `n` are indexed by the type `cell C n`. The
ambient space is not assumed to be Hausdorff. -/
def IsFinite (C : Set X) [CWComplex C] : Prop :=
  _root_.Finite (Σ n, cell C n)

end Topology.CWComplex
