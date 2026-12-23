import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Subinvariant vectors of a real matrix

A vector `w ≥ 0` with `M w ≤ r w` bounds the growth of the powers of a non-negative matrix `M` by
those of the number `r`; this is the easy half of the Perron–Frobenius theory.

## Main definition

* `Published2.PerronFrobenius.IsSubinvariant M r w`: `w` is such a vector, and not zero.
-/

open Matrix

namespace Published2.PerronFrobenius

/-- The vector `w` is **subinvariant** for the real square matrix `M`, with the factor `r`: its
entries are non-negative, not all of them are zero, and `M w ≤ r w`, entry by entry.

Original citation: Seneta, Non-negative Matrices and Markov Chains.
See more: Altenberg, A Sharpened Condition for Strict Log-Convexity of the Spectral Radius via the
Bipartite Graph, arXiv:1208.1036, Theorem 6 -/
structure IsSubinvariant {n : Type*} [Fintype n] (M : Matrix n n ℝ) (r : ℝ) (w : n → ℝ) : Prop where
  nonneg : 0 ≤ w
  ne_zero : w ≠ 0
  mulVec_le : M *ᵥ w ≤ r • w

end Published2.PerronFrobenius
