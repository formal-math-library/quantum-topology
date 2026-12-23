import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Regular linearised chord diagrams and Fishburn matrices

Stoimenow bounds the number of Vassiliev invariants of degree `d` by the number `ξ_d` of regular
linearised chord diagrams with `d` chords. The same numbers, the Fishburn numbers, count the
Fishburn matrices.

## Main definitions

* `Published2.Fishburn.IsRegular D`: the linearised chord diagram `D` is regular.
* `Published2.Fishburn.regularNumber d`: the number `ξ_d`.
* `Published2.Fishburn.matrices k n`: the Fishburn matrices of size `k` and weight `n`.
-/

namespace Published2.Fishburn

/-- A linearised chord diagram is **regular** if no two nested chords have neighbouring left ends or
neighbouring right ends: when the chord from `j` to `pair j` lies inside the chord from `i` to
`pair i`, there are further points between `i` and `j` and between `pair j` and `pair i`.

See more: ohtsuki-problems-invariants p.35
Convention: the source names the diagrams; the condition is the one of Stoimenow's paper to which it refers. -/
def IsRegular (D : LinearChordDiagram) : Prop :=
  ∀ i j, i < j → j < D.pair j → D.pair j < D.pair i → i + 1 < j ∧ D.pair j + 1 < D.pair i

/-- The number `ξ_d` of regular linearised chord diagrams with `d` chords.

See more: ohtsuki-problems-invariants p.35 -/
noncomputable def regularNumber (d : ℕ) : ℕ :=
  Nat.card {D : LinearChordDiagram // D.degree = d ∧ IsRegular D}

/-- The **Fishburn matrices** of size `k` and weight `n`: the upper triangular `k × k` matrices of
natural numbers with the sum `n` of all entries in which no row and no column is zero.

See more: standard textbooks -/
def matrices (k n : ℕ) : Set (Matrix (Fin k) (Fin k) ℕ) :=
  {M | M.BlockTriangular id ∧ ∑ i, ∑ j, M i j = n ∧ (∀ i, ∃ j, M i j ≠ 0) ∧ ∀ j, ∃ i, M i j ≠ 0}

end Published2.Fishburn
