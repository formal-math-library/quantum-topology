import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# CW decompositions of a Hausdorff space

A CW complex in the sense of Whitehead, as Milnor and Stasheff present it: a Hausdorff space
together with a partition into cells. The partition is a family of subsets with a dimension
for each, and `Topology.IsCWDecomposition` collects the four requirements on it. Mathlib's
`Topology.CWComplex` instead carries a choice of characteristic maps.

## Main definition

* `Topology.IsCWDecomposition e dim`: the family `e` of subsets of a Hausdorff space, with
  dimensions `dim`, is the family of cells of a CW complex.
-/

namespace Topology

open Set Metric

/-- The family `e : ι → Set K` of subsets of a Hausdorff space `K`, with dimensions
`dim : ι → ℕ`, is the partition into cells of a CW complex with underlying space `K`. The
sets `e i` are pairwise disjoint and cover `K`, and
1. for each `i` some map `f` from the Euclidean space of dimension `dim i` to `K`, continuous on
   the closed unit ball, restricts on the open unit ball to a homeomorphism onto `e i` (a
   characteristic map of the cell `e i`);
2. a point of the closure of `e i` outside `e i` lies in a cell `e j` with `dim j < dim i`;
3. every point of `K` lies in a finite subcomplex, that is in a closed subset of `K` which is
   the union of finitely many cells;
4. a subset of `K` is closed as soon as its intersection with each finite subcomplex is closed.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.14.
See more: Brooke-Taylor, Products of CW complexes, arXiv:1710.05296, Definition 5 (§2); Sossinsky,
Topology-2; Miller, Lectures on Algebraic Topology, Definition 48.1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.15.
See more: Brooke-Taylor, Products of CW complexes, arXiv:1710.05296, Definition 5 (§2); Sossinsky,
Topology-2; Miller, Lectures on Algebraic Topology, Definition 48.1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.123.
See more: Brooke-Taylor, Products of CW complexes, arXiv:1710.05296, Definition 5 (§2); Sossinsky,
Topology-2; Miller, Lectures on Algebraic Topology, Definition 48.1 -/
structure IsCWDecomposition {K : Type*} [TopologicalSpace K] [T2Space K] {ι : Type*}
    (e : ι → Set K) (dim : ι → ℕ) : Prop where
  /-- Distinct cells are disjoint. -/
  disjoint (i j : ι) : i ≠ j → Disjoint (e i) (e j)
  /-- The cells cover the space. -/
  exists_mem (x : K) : ∃ i, x ∈ e i
  /-- Each cell has a characteristic map. -/
  exists_characteristicMap (i : ι) : ∃ f : EuclideanSpace ℝ (Fin (dim i)) → K,
    ContinuousOn f (closedBall 0 1) ∧
      ∃ h : ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 ≃ₜ e i, ∀ x, (h x : K) = f x
  /-- The boundary of a cell lies in cells of lower dimension. -/
  exists_dim_lt (i : ι) (x : K) : x ∈ closure (e i) → x ∉ e i → ∃ j, dim j < dim i ∧ x ∈ e j
  /-- Closure finiteness: every point lies in a finite subcomplex. -/
  exists_finite_subcomplex (x : K) :
    ∃ s : Set ι, s.Finite ∧ IsClosed (⋃ i ∈ s, e i) ∧ x ∈ ⋃ i ∈ s, e i
  /-- Weak topology: a set that meets every finite subcomplex in a closed set is closed. -/
  isClosed_of_forall_inter (A : Set K) :
    (∀ s : Set ι, s.Finite → IsClosed (⋃ i ∈ s, e i) → IsClosed (A ∩ ⋃ i ∈ s, e i)) →
      IsClosed A

end Topology
