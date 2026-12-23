import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Piecewise linear homeomorphisms of bounded complexity

A piecewise linear homeomorphism of a vector space that moves only the points of a bounded set is
affine on each cell of some finite arrangement of hyperplanes. The number of the hyperplanes
measures how complicated it is.

## Main definition

* `Published3.IsPLOfComplexityLE N f`: the homeomorphism `f` has bounded support and is affine on
  each cell of an arrangement of at most `N` hyperplanes.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homeomorphism `f` of the real vector space `E` is a **piecewise linear homeomorphism with
compact support of complexity at most `N`**. The points that `f` moves form a bounded set. There
are `N` affine functionals on `E`, not necessarily different, such that on each set of points at
which the functionals have given signs `f` agrees with an affine map.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Lurie, Piecewise Linear Topology, Lecture 2)
Convention: `E` has finite dimension in the usual definition; a piecewise linear homeomorphism with bounded support is one of complexity at most `N` for some `N`. -/
def IsPLOfComplexityLE (N : ℕ) (f : E ≃ₜ E) : Prop :=
  Bornology.IsBounded {x | f x ≠ x} ∧
    ∃ l : Fin N → E →ᵃ[ℝ] ℝ, ∀ s : Fin N → SignType, ∃ a : E →ᵃ[ℝ] E,
      ∀ x, (∀ i, SignType.sign (l i x) = s i) → f x = a x

end Published3
