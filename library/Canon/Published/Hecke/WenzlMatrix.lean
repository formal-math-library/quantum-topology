import Canon.Published.Young.AdmissibleTableau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The matrices of Wenzl's representations

Wenzl's representations of the Hecke algebras of type `A` at `q = e^{±2πi/r}` act on vector spaces
with a basis `v_t` indexed by the `(k, r)`-admissible standard tableaux `t` of one shape. An
idempotent generator sends `v_t` to `α v_t + β v_{t'}`, where `t'` is the tableau `t` with two
consecutive numbers exchanged. The coefficients depend on the positions of these two numbers only.

## Main definitions

* `Published.Hecke.wenzlCoefficient r d`: the coefficient `α` for two numbers at the distance `d`.
* `Published.Hecke.wenzlMatrix k r μ n i`: the matrix of the `i`-th idempotent generator on the
  span of the `(k, r)`-admissible standard tableaux of shape `μ` with `n` cells.
-/

noncomputable section

namespace Published.Hecke

open Real Young

/-- The diagonal coefficient `α = [d + 1] / ([2] [d])` of Wenzl's representations at
`q = e^{±2πi/r}`, with the quantum integers
`[m] = (q^{m/2} - q^{-m/2}) / (q^{1/2} - q^{-1/2}) = sin (mπ/r) / sin (π/r)`, of which `[2]` is
`2 cos (π/r)`. -/
def wenzlCoefficient (r : ℕ) (d : ℤ) : ℝ :=
  sin ((d + 1) * π / r) / (2 * cos (π / r) * sin (d * π / r))

/-- The matrix of the idempotent generator `e_i` of the Hecke algebra on `n` strands in *Wenzl's
representation* at `q = e^{±2πi/r}`, on the span of the `(k, r)`-admissible standard tableaux of
shape `μ` with `n` cells.

Let `d` be the content of the cell of `t` with the number `i` minus the content of the cell with
the number `i + 1`. The column of `t` has the entry `α = [d + 1] / ([2] [d])` at `t` itself. It has
the entry `β = √(α (1 - α))` at the tableau that arises from `t` by the exchange of `i` and
`i + 1`, if this is a `(k, r)`-admissible standard tableau. All other entries are `0`.

See more: flw-two-eigenvalue-problem p.9
Convention: generators and the numbers of the cells are counted from 0; the source has `2 ≤ k < r`, and then `[2]` and `[d]` are not `0`. -/
def wenzlMatrix (k r : ℕ) (μ : YoungDiagram) (n : ℕ) (i : Fin (n - 1)) :
    Matrix (AdmissibleTableau k r μ n) (AdmissibleTableau k r μ n) ℝ :=
  fun s t =>
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, by omega⟩
    let α := wenzlCoefficient r (content (t.1.1.symm a) - content (t.1.1.symm b))
    if s = t then α else if s.1.1 = t.1.1.trans (Equiv.swap a b) then √(α * (1 - α)) else 0

end Published.Hecke

end
