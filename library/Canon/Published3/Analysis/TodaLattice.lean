/-
The force of a generalised Toda lattice.
-/
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Complex.Exponential

/-!
# Generalised Toda lattices

A generalised Toda lattice is the mechanical system in a Euclidean space whose potential energy is a
sum of exponentials of linear functions, `U(q) = ∑ r_i exp ⟨ψ_i, q⟩`.  For the simple roots `ψ_i` of
a semisimple Lie algebra it is completely integrable; the simple roots of `sl_n` give the lattice of
Toda, in which particles on a line interact with their neighbours.

## Main definition

* `Published3.todaForce r ψ q`: the force at the position `q`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Published3

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **force of a generalised Toda lattice** at the position `q`, with the constants `r_i` and
the vectors `ψ_i` of a Euclidean space: `-∑ r_i exp ⟨ψ_i, q⟩ ψ_i`.  This is minus the gradient of
the potential `∑ r_i exp ⟨ψ_i, q⟩`, so that the equation of motion is `q'' = todaForce r ψ q`.

See more: B. Kostant, The solution to a generalized Toda lattice and representation theory (1979), introduction
Convention: unit masses; linear functions are given by vectors; the constants may have any sign and the vectors are arbitrary, simple roots in the case of the source. -/
def todaForce (r : ι → ℝ) (ψ : ι → V) (q : V) : V :=
  -∑ i, (r i * Real.exp ⟪ψ i, q⟫) • ψ i

end Published3

end
