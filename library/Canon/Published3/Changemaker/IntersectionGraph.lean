/-
The intersection graph of a basis of a sum of linear lattices.
-/
import Canon.Published3.Changemaker.Intervals
import Canon.Published3.Changemaker.LinearModel
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The intersection graph

The vectors of the standard basis of a changemaker lattice that is a sum of linear lattices are, up
to sign, the classes of intervals of generators.  Two of them are joined in the intersection graph
when their intervals abut.

## Main definitions

* `Published3.abuttingGraph T`: the graph of a family of intervals, with an edge where two abut.
* `Published3.LinearModel.intersectionGraph M v`: the intersection graph of the vectors `v i`.
-/

namespace Published3

variable {ι : Type*}

/-- The graph `G(𝒯)` of a collection `𝒯 = {T₁, …, T_k}` of intervals of a linear lattice, or of a
sum of linear lattices: the vertices are the intervals, and two of them are joined by an edge when
they abut.

See more: greene-lens-space-realization p.16
Convention: the vertices are the indices of the intervals; the classes of the intervals need not be linearly independent. -/
def abuttingGraph {m : ℕ} {n : Fin m → ℕ} (T : ι → Finset (Σ s, Fin (n s))) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => AbuttingIntervals (T i) (T j)

namespace LinearModel

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (κ → ℤ)} (M : LinearModel L)

/-- The interval `T` of a vector `x = ±[T]` of a lattice that is a sum of linear lattices: the set
of the generators that occur in `x`. -/
def interval (x : L) : Finset (Σ k, Fin (M.rank k)) :=
  {i | M.toLinearEquiv x i ≠ 0}

/-- The **intersection graph** `G(S)` of the standard basis `S = {v₁, …, vₙ}` of a changemaker
lattice that is a sum of linear lattices. Each `v_i` is up to sign the class `[T_i]` of an interval
`T_i`; the vertices of the graph are the vectors `v_i`, and `v_i` and `v_j` are joined by an edge
when the intervals `T_i` and `T_j` abut.

See more: greene-lens-space-realization p.23
Convention: the vertices are the indices of the vectors; `v` is any family of vectors of a lattice that is a sum of linear lattices, and `T_i` is the set of the generators that occur in `v_i`. -/
def intersectionGraph (v : ι → L) : SimpleGraph ι :=
  abuttingGraph fun i => M.interval (v i)

end LinearModel

end Published3
