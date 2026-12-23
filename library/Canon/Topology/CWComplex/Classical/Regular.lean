import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Finite regular cell complexes

## Main definitions

* `Topology.FiniteRegularCWComplex`: a finite cell complex in which the boundary of every cell is
  a union of cells of lower dimension, kept as a subset of some `ℝᵈ` with its skeleta.
-/

open Topology

noncomputable section

namespace Topology

/-- A finite regular cell complex: a space built from finitely many points by attaching finitely
many cells, such that the boundary of each cell is a union of cells of lower dimension.

The complex is kept as a subset `carrier` of some `ℝᵈ` with its skeleta: `skeletonLT n` is the
union of the cells of dimension `< n`. The last field asks that some CW structure on the carrier
has finitely many cells, has these skeleta, and has, for each cell, a frontier (the image of the
boundary sphere under the characteristic map) equal to a union of closed cells of lower
dimension. Nothing is asked of the characteristic maps on the boundary sphere: the circle with
one vertex and one edge is a finite regular cell complex.

See more: costello-tcft-calabi-yau p.47
Convention: regular is the source's condition on boundaries of cells, not injectivity of the characteristic maps on closed balls; the skeleton `X_i` of cells of dimension at most `i` is `skeletonLT (i + 1)`; the cell structure itself is not kept. -/
structure FiniteRegularCWComplex where
  /-- The dimension `d` of the Euclidean space `ℝᵈ` that contains the complex. -/
  ambientDim : ℕ
  /-- The underlying space of the complex, a subset of `ℝᵈ`. -/
  carrier : Set (Fin ambientDim → ℝ)
  /-- The skeleta of the complex: `skeletonLT n` is the union of its cells of dimension `< n`. -/
  skeletonLT : ℕ → Set (Fin ambientDim → ℝ)
  /-- Some CW structure on the carrier has finitely many cells, each with frontier a union of
  closed cells of lower dimension, and has the given skeleta. -/
  exists_cwComplex : ∃ h : CWComplex carrier, letI := h;
    RelCWComplex.Finite carrier ∧
      (∀ (n : ℕ) (i : RelCWComplex.cell carrier n),
        ∃ I : ∀ m, Set (RelCWComplex.cell carrier m),
          RelCWComplex.cellFrontier n i = ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j) ∧
      ∀ n : ℕ, (RelCWComplex.skeletonLT carrier n : Set (Fin ambientDim → ℝ)) = skeletonLT n

namespace FiniteRegularCWComplex

variable (X : FiniteRegularCWComplex)

/-- A CW structure on the carrier of a finite regular cell complex with the properties asked in
its definition. Only its skeleta matter, and they are those kept in the complex
(`skeletonLT_eq`). -/
instance cwComplex : CWComplex X.carrier := X.exists_cwComplex.choose

/-- The chosen CW structure has finitely many cells. -/
instance finite : RelCWComplex.Finite X.carrier := X.exists_cwComplex.choose_spec.1

/-- In the chosen CW structure the frontier of each cell is a union of closed cells of lower
dimension. -/
theorem exists_cellFrontier_eq (n : ℕ) (i : RelCWComplex.cell X.carrier n) :
    ∃ I : ∀ m, Set (RelCWComplex.cell X.carrier m),
      RelCWComplex.cellFrontier n i = ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j :=
  X.exists_cwComplex.choose_spec.2.1 n i

/-- The skeleta of the chosen CW structure are the skeleta kept in the complex. -/
theorem skeletonLT_eq (n : ℕ) :
    (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ)) = X.skeletonLT n :=
  X.exists_cwComplex.choose_spec.2.2 n

end FiniteRegularCWComplex

end Topology
