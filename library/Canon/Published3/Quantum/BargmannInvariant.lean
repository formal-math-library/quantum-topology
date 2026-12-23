/-
The Bargmann invariant of a sequence of directions of a spin one half.
-/
import Canon.SU2Rep.TraceForm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Bargmann invariant

A state of a spin one half is a line of spinors in `ℂ²`, and it is given by a unit vector `n` of
space, the direction of the spin. The trace of the product of the projectors onto the states of the
directions `n₁, …, n_k` is the Bargmann invariant of the sequence. Its argument is, up to sign, the
geometric phase that the spinor collects on the closed polygon of these directions.

## Main definitions

* `Published3.spinProjector n`: the projector `(1 + n · σ) / 2` onto the spinors of direction `n`.
* `Published3.bargmannInvariant l`: the Bargmann invariant of the sequence `l`.
-/

noncomputable section

namespace Published3

/-- The projector `(1 + n · σ) / 2` of `ℂ²` onto the spinors of direction `n`, where `n` is a unit
vector of space and `n · σ = n₁ σ₁ + n₂ σ₂ + n₃ σ₃` for the Pauli matrices. -/
def spinProjector (n : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ a, (n a : ℂ) • SU2Rep.pauliMatrix a)

/-- The **Bargmann invariant** of a sequence `n₁, …, n_k` of directions of a spin one half, unit
vectors of space: the trace `Tr (P(n₁) ⋯ P(n_k))` of the product of the projectors `P(n)` onto the
spinors of these directions, `P(n) = (1 + n · σ) / 2`. If `ψ₁, …, ψ_k` are unit spinors of these
directions, it is the product `⟨ψ₁, ψ₂⟩ ⟨ψ₂, ψ₃⟩ ⋯ ⟨ψ_k, ψ₁⟩`. Its argument is, up to sign, the
geometric phase of Pancharatnam and Berry of the closed polygon of the directions.

Original citation: Bargmann, Note on Wigner's theorem on symmetry operations.
See more: standard notion (Oszmaniec, Brod and Galvão, Measuring relational information between quantum states,
and applications, arXiv:2109.10006, main text, mixed-state Bargmann invariants (after Bargmann,
1964))
Convention: the vectors are meant to be unit vectors. The value of the empty sequence is `2`. -/
def bargmannInvariant (l : List (EuclideanSpace ℝ (Fin 3))) : ℂ :=
  (l.map spinProjector).prod.trace

end Published3

end
