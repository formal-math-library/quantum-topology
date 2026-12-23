import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Cellular maps in the strong sense

A cell complex is a space cut into open cells, each homeomorphic to a Euclidean space.  An
orbi-cell complex allows each cell to be the quotient of a Euclidean space by a finite group of
homeomorphisms; cell complexes are the case in which all these groups are trivial.  In both, each
cell has a characteristic map from a closed disc, the closure of a cell meets finitely many cells,
its frontier lies in cells of lower dimension and the space has the weak topology of the closed
cells.  A continuous map of such
complexes is cellular in the strong sense when the preimage of each skeleton is the skeleton of
the same dimension.

## Main definitions

* `Topology.OrbiCellComplex X`: the structure of an orbi-cell complex on the space `X`.
* `Topology.OrbiCellComplex.skeleton`: the union of the cells of dimension at most `i`.
* `Topology.IsStronglyCellular K L f`: the preimage under `f` of each skeleton of `L` is the
  skeleton of `K` of the same dimension.
-/

namespace Topology

open Set

universe w

/-- The structure of an orbi-cell complex on a space `X`: a partition of `X` into cells, each
with a dimension, such that a cell of dimension `n` is, with the subspace topology, the quotient
of `ℝⁿ` by a finite group of homeomorphisms, together with the conditions of a CW complex.

These are that `X` is Hausdorff, that each cell has a characteristic map, that the frontier
`closure e ∖ e` of a cell lies in cells of lower dimension, that the closure of a cell meets
finitely many cells and that a set is closed when its intersection with the closure of each cell
is closed.  The characteristic map is a continuous map of the closed unit disc to `X` which on the
open disc, identified with `ℝⁿ` by `Homeomorph.unitBall`, is the quotient map of the cell; so the
closure of a cell is compact.  A cell complex is the case of trivial groups.  Neither the group
nor the maps of a cell are part of the data. -/
structure OrbiCellComplex (X : Type*) [TopologicalSpace X] where
  /-- The index type of the cells. -/
  ι : Type w
  /-- The cell of an index. -/
  cell : ι → Set X
  /-- The dimension of a cell. -/
  dim : ι → ℕ
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- Two different cells are disjoint. -/
  pairwise_disjoint : Pairwise fun j k => Disjoint (cell j) (cell k)
  /-- Every point lies in a cell. -/
  exists_mem_cell : ∀ x, ∃ j, x ∈ cell j
  /-- A cell of dimension `n` is the quotient of `ℝⁿ` by a finite group of homeomorphisms, and
  the quotient map extends continuously to the closed unit disc. -/
  exists_orbitMap : ∀ j,
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin (dim j)) ≃ₜ EuclideanSpace ℝ (Fin (dim j))))
      (φ : EuclideanSpace ℝ (Fin (dim j)) → cell j),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (dim j))) 1, X),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v
  /-- The frontier of a cell lies in cells of lower dimension. -/
  exists_dim_lt : ∀ j, ∀ x ∈ closure (cell j), x ∉ cell j → ∃ k, dim k < dim j ∧ x ∈ cell k
  /-- The closure of a cell meets finitely many cells. -/
  finite_inter_closure : ∀ j, {k | (closure (cell j) ∩ cell k).Nonempty}.Finite
  /-- The space has the weak topology of the closures of the cells. -/
  isClosed_of_inter_closure : ∀ A : Set X,
    (∀ j, IsClosed (A ∩ closure (cell j))) → IsClosed A

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The skeleton `X_i` of an orbi-cell complex: the union of its cells of dimension at most
`i`. -/
def OrbiCellComplex.skeleton (K : OrbiCellComplex X) (i : ℕ) : Set X :=
  ⋃ j, ⋃ (_ : K.dim j ≤ i), K.cell j

/-- Let `X` and `Y` be cell complexes or orbi-cell complexes, with skeleta `X_i` and `Y_i`, the
unions of the cells of dimension at most `i`.  A continuous map `f : X → Y` is *cellular in the
strong sense* when `f⁻¹(Y_i) = X_i` for every `i`.

See more: costello-tcft-calabi-yau p.33
See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.33
See more: costello-tcft-calabi-yau p.32
Convention: an orbi-cell of dimension `n` is a quotient of `ℝⁿ` by a finite group of homeomorphisms; complexes, with cells or orbi-cells, are Hausdorff, have characteristic maps on closed discs, are closure-finite and have the weak topology; maps are continuous, as on p.47. -/
def IsStronglyCellular (K : OrbiCellComplex X) (L : OrbiCellComplex Y) (f : C(X, Y)) : Prop :=
  ∀ i : ℕ, f ⁻¹' L.skeleton i = K.skeleton i

end Topology
