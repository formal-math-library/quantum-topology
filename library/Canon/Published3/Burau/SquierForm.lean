/-
Squier's form, which the Burau matrices preserve.
-/
import Mathlib.Algebra.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Squier's form

The Burau representation of the braid group is unitary for a sesquilinear form found by Squier. The
form makes sense for every representation of the free group on which the braid group acts.

## Main definition

* `Published3.squierForm`: the matrix of the form.
-/

namespace Published3

/-- **Squier's form** of invertible elements `a₁, …, aₙ` of a ring, the values of a representation
of the free group on the generators `x₁, …, xₙ`. It is the upper triangular matrix `Ω` with the
entries `(1 - aᵢ) (1 - aⱼ⁻¹)` for `i < j` and `1 - aᵢ⁻¹` on the diagonal. If all `aᵢ` are `t`, the
unreduced Burau matrix `J` of every braid satisfies `J Ω J* = Ω`, where `*` transposes a matrix and
exchanges `t` and `t⁻¹`.

See more: standard notion (D. Bar-Natan, A note on the unitarity property of the Gassner invariant)
See more: standard notion (C. Squier, The Burau representation is unitary, Proc. Amer. Math. Soc. 90 (1984))
Convention: Bar-Natan's triangular matrix, with `(1 - aᵢ)⁻¹` on the diagonal and `1` above it, becomes `Ω` when its rows are multiplied by `1 - aᵢ` and its columns by `1 - aⱼ⁻¹`. Squier's own matrix, with `s + s⁻¹` on the diagonal and `-1` next to it, is `Ω` for `t = s²`, restricted to the reduced Burau representation and divided by `s - s⁻¹`. -/
def squierForm {R : Type*} [Ring R] {n : ℕ} (a : Fin n → Rˣ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i < j then (1 - a i) * (1 - ↑(a j)⁻¹) else if i = j then 1 - ↑(a i)⁻¹ else 0

end Published3
