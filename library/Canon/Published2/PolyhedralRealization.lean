import Canon.AlgebraicTopology.FundamentalGroupoid.PolyhedralComplex

/-!
# Polyhedral realisations of cell complexes

A combinatorial cell complex, for instance a finite set of polyhedra with a pairing of some of their
faces, is known by its partially ordered set of cells. A realisation places each cell in a vector
space as a convex polytope, such that these polytopes form a polyhedral complex with the given
incidences.

## Main definitions

* `Published2.IsPolyhedralRealization c`: the polytopes `c x` realise the complex whose cells are
  the elements `x` of a partially ordered set.
-/

namespace Published2

variable {P : Type*} [PartialOrder P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let the elements of the partially ordered set `P` be the cells of a combinatorial complex, where
`x ≤ y` says that the cell `x` is `y` or lies on its boundary. The subsets `c x` of the real normed
space `E`, one for each cell `x`, form a **polyhedral realisation** of the complex: they are the
cells of a polyhedral complex, so they are convex polytopes which meet in common faces, and `c x` is
contained in `c y` exactly when `x ≤ y`. The underlying space of the realisation is the union of the
sets `c x`.

See more: standard textbooks
Convention: the empty face is not among the cells; infinitely many cells are allowed, and then every point of `E` has a neighbourhood that meets only finitely many of them. -/
def IsPolyhedralRealization (c : P → Set E) : Prop :=
  Topology.IsPolyhedralComplex (Set.range c) ∧ ∀ x y, c x ⊆ c y ↔ x ≤ y

end Published2
