import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.CWComplex.Classical.Graph
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.Homotopy.Contractible

open Set

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

/-- Not the library's main version. A *graph* is a 1-dimensional CW
complex: a CW complex with no cells of dimension `≥ 2`. Its vertices are the 0-cells `cell C 0`
and its edges the open 1-cells `openCell 1 e`; the two endpoints of an edge may coincide. No
finiteness or local finiteness is imposed; a *finite graph* is
`[IsGraph C] [Topology.RelCWComplex.Finite C]`. The empty complex is a graph. -/
class IsGraphOld : Prop where
  /-- There are no cells of dimension `n ≥ 2`. -/
  isEmpty_cell : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell C n)

end Topology.CWComplex

namespace Topology.CWComplex.Sanity

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A CW complex with no cells in any dimension `n ≥ 2` is a graph, and that vanishing is exactly
the defining field. Catches an off-by-one bound (no cells of dimension `≥ 3`, admitting 2-cells),
under which `h` is not a valid field. Catalogue: ht-def-graph. -/
theorem isGraph_mk_isEmpty_cell_old (h : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell C n)) :
    (IsGraphOld.mk h).isEmpty_cell = h :=
  rfl

end Topology.CWComplex.Sanity
