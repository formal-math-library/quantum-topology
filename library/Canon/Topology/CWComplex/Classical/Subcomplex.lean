import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Subcomplexes of a CW complex

A subcomplex of a CW complex is a closed subset that is a union of cells. Mathlib bundles such a
subset with a choice of cells as `Topology.RelCWComplex.Subcomplex`; here the property of a subset
is stated on its own.

## Main definition

* `Topology.CWComplex.IsSubcomplex C A`: the subset `A` is a subcomplex of the CW complex `C`.
-/

namespace Topology.CWComplex

open RelCWComplex

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A` of a space `X` is a subcomplex of a CW complex `C` in `X` when `A` is closed and
`A` is the union of a family of open cells of `C`.

See more: standard textbooks
Convention: a CW complex is a subset `C` of an ambient space `X` with Mathlib's structure
`Topology.CWComplex C`, and closedness is asked in `X`, as for Mathlib's `Subcomplex`. For a
Hausdorff `X` the complex `C` is closed in `X`, so this is closedness in `C`; for other `X`, which
the source does not consider, it is the stricter condition. The cells of the family are the open
cells, the images of the open balls under the characteristic maps. -/
def IsSubcomplex (C : Set X) [CWComplex C] (A : Set X) : Prop :=
  IsClosed A ∧ ∃ I : ∀ n, Set (cell C n), A = ⋃ (n : ℕ) (i : I n), openCell (C := C) n i

end Topology.CWComplex
