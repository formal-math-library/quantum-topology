/-
Incidence numbers of a CW complex.
-/
import Canon.Lemmas.Links2.CellularIncidence.Basis

/-!
# Incidence numbers

The group of cellular `n`-chains of a CW complex is free with the `n`-cells as a basis.  In these
bases the boundary map is a matrix of integers, the incidence numbers of the cells.

## Main definitions

* `Published2.CellularIncidence.cellBasis C n`: the basis of the cellular `n`-chains.
* `Published2.CellularIncidence.incidenceNumber e f`: the incidence number of an `(n + 1)`-cell `e`
  and an `n`-cell `f`.
-/

open Topology Topology.RelCWComplex

namespace Published2.CellularIncidence

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The basis of the group of cellular `n`-chains of the CW complex `C` that is made of its
`n`-cells.  A cell is oriented by its characteristic map.

See more: standard notion (Møller, From singular chains to Alexander Duality, (1.70)–(1.71), Theorem 1.72;
Ranicki, Algebraic and Geometric Surgery, Definition 3.31; May, A Concise Course in Algebraic
Topology) -/
noncomputable def cellBasis (n : ℕ) :
    Module.Basis (cell C n) ℤ ((cellularChainComplexB ℤ (id : X → X) C).X n) :=
  .mk (linearIndependent_cellClass C n) (top_le_span_cellClass C n)

variable {C}

/-- The *incidence number* of an `(n + 1)`-cell `e` and an `n`-cell `f` of a CW complex: the
coefficient of `f` in the cellular boundary of `e`.

See more: standard notion (Møller, From singular chains to Alexander Duality, (1.70)–(1.71), Theorem 1.72;
Ranicki, Algebraic and Geometric Surgery, Definition 3.31; May, A Concise Course in Algebraic
Topology) -/
noncomputable def incidenceNumber {n : ℕ} (e : cell C (n + 1)) (f : cell C n) : ℤ :=
  (cellBasis C n).repr
    ((cellularChainComplexB ℤ (id : X → X) C).d (n + 1) n (cellBasis C (n + 1) e)) f

end Published2.CellularIncidence
