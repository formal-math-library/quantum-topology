/-
Counts of the empty rectangles of a grid diagram.
-/
import Canon.Grid.State
import Canon.Published3.Grid.Multiplicity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Counts of rectangles on the grid complex

The differential of the grid complex counts all empty rectangles.  The empty rectangles that avoid
the decorations `X`, all of them or those of some columns, give the differentials of graded objects
of the complex, and those that contain a given `X` give a homotopy between two of its variables.

## Main definitions

* `Published3.Grid.rectangleCount G k S P`: the count, with the signs `S`, of the empty rectangles
  with the property `P`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The signed count of the empty rectangles with the property `P`, an endomorphism of the grid
complex `C⁻(G)` that is linear over `k[U_1, …, U_n]`.  It sends a grid state `x` to the sum, over
the empty rectangles `r` with this property that start at `x`, of
`S(r) · U_1^{O_1(r)} ⋯ U_n^{O_n(r)} · y`, where `r` ends at `y`.

* For all empty rectangles it is the differential of `C⁻(G)`.
* For those that contain the `X` of column `j` it is the map `H` which is a homotopy between the
  multiplications by the variable of the `O` in the row and by that of the `O` in the column of this
  `X`.
* For those that contain no `X` it is the differential of the associated graded object `CL⁻(G)`; the
  empty rectangles that contain the `X` of column `j` and no other `X` give the same homotopy there.

See more: most-combinatorial-link-floer p.10
See more: most-combinatorial-link-floer p.26
Convention: `P` is any property of rectangles, where the source has the cases listed; `S` is any function to the signs, the source's being a sign assignment over the integers and constant over the field with two elements. -/
noncomputable def rectangleCount (G : Grid.Diagram n) (k : Type*) [CommRing k]
    (S : Grid.EmptyRectB n → ℤˣ) (P : Grid.RectB n → Prop) [DecidablePred P] :
    (Grid.State n →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Grid.State n →₀ MvPolynomial (Fin n) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
    ∑ r : Grid.EmptyRectB n with r.src = x ∧ P r.rect,
      Finsupp.single r.tgt (((S r : ℤ) : MvPolynomial (Fin n) k) * uMonomial k G r.rect.chain)

end Published3.Grid
