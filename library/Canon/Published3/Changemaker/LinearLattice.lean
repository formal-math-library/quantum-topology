/-
Sums of linear lattices and their intervals.
-/
import Canon.Published3.Lisca.LinearLattice
import Mathlib.Data.Matrix.Block

/-!
# Sums of linear lattices

A linear lattice has generators `x₁, …, xₙ`, of which only neighbours have a product other than
zero.  In a sum of linear lattices a run of consecutive generators of one summand is an interval,
and the sum of its generators is a vector of the lattice.

## Main definitions

* `Published3.linearLatticeSum a`: the inner products of the generators of a sum of linear lattices.
* `Published3.IsLinearInterval T`: the set `T` of generators is an interval.
* `Published3.vertexSum T`: the vector `[T]`, the sum of the generators in `T`.
-/

namespace Published3

variable {m : ℕ} {n : Fin m → ℕ}

/-- A **sum `L = ⨁ L_k` of linear lattices**, given by the matrix of its inner product in the
generators of the summands `L₁, …, L_m`.  The summand `L_k` is the linear lattice with the weights
`a k` and has `n k` generators; generators of different summands are orthogonal.

See more: greene-lens-space-realization p.14
Convention: the weights are any integers, the source's being at least `2`. -/
noncomputable def linearLatticeSum (a : (k : Fin m) → Fin (n k) → ℤ) :
    Matrix (Σ k, Fin (n k)) (Σ k, Fin (n k)) ℤ :=
  Matrix.blockDiagonal' fun k => Lisca.linearLattice (a k)

/-- A set `T` of generators of a sum of linear lattices is an **interval**: it consists of the
generators `x_i, x_{i+1}, …, x_j` of one of the summands, for some `i ≤ j`.

See more: greene-lens-space-realization p.14 -/
def IsLinearInterval (T : Finset (Σ k, Fin (n k))) : Prop :=
  ∃ (k : Fin m) (i j : Fin (n k)), i ≤ j ∧
    T = (Finset.Icc i j).map (Function.Embedding.sigmaMk k)

/-- Whether a set of generators is an interval can be decided: there are finitely many ends. -/
instance IsLinearInterval.instDecidable (T : Finset (Σ k, Fin (n k))) :
    Decidable (IsLinearInterval T) :=
  inferInstanceAs (Decidable (∃ (k : Fin m) (i j : Fin (n k)), i ≤ j ∧
    T = (Finset.Icc i j).map (Function.Embedding.sigmaMk k)))

/-- The **class `[T]`** of a set `T` of generators of a lattice: the sum of the generators in `T`,
by its coordinates in all the generators.

See more: greene-lens-space-realization p.12 -/
def vertexSum {ι : Type*} [DecidableEq ι] (T : Finset ι) : ι → ℤ :=
  ∑ v ∈ T, Pi.single v 1

end Published3
