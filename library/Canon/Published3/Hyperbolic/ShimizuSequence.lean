import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The sequence of Shimizu and Leutbecher

Let a discrete group of Möbius transformations of the upper half-space contain a translation `T`
and an element `M` that moves the point `∞`. Shimizu's lemma bounds the lower left entry of `M`
from below, and so separates the horoballs of a cusp. Its proof conjugates `T` by `M`, then by the
result, and so on: if the entry were too small, these conjugates would run into `T`.

## Main definition

* `Published3.Hyperbolic.shimizuSequence T M`: the sequence `M, M T M⁻¹, …` of matrices.
-/

namespace Published3.Hyperbolic

open Matrix

/-- The Shimizu–Leutbecher sequence of the matrices `T` and `M` of `SL(2, ℂ)`: it starts with
`A₀ = M`, and each term conjugates `T` into the next one, `Aₙ₊₁ = Aₙ T Aₙ⁻¹`.

See more: standard textbooks
Convention: in Shimizu's lemma `T` is the matrix of a translation; here it is any matrix of determinant one. -/
def shimizuSequence (T M : SpecialLinearGroup (Fin 2) ℂ) : ℕ → SpecialLinearGroup (Fin 2) ℂ
  | 0 => M
  | n + 1 => shimizuSequence T M n * T * (shimizuSequence T M n)⁻¹

end Published3.Hyperbolic
