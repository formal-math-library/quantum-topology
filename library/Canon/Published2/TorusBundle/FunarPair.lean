/-
Two matrices whose torus bundles have the same quantum invariants.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# A pair of torus bundles with the same quantum invariants

Funar found pairs of hyperbolic matrices `A`, `B` in `SL(2, ℤ)` for which the torus bundles `M_A`
and `M_B` (`Manifold3.TorusBundle`) have different fundamental groups and equal
Reshetikhin–Turaev invariants. The first pair of his list has trace `443`: `A` and `B` are
conjugate modulo every `m`, but `A` is conjugate neither to `B` nor to `B⁻¹` over the integers.

## Main definitions

* `Published2.TorusBundle.funarA`, `Published2.TorusBundle.funarB`: the two matrices of this pair.
-/

namespace Published2.TorusBundle

open scoped MatrixGroups

/-- The matrix `A = (1, 21; 21, 442)` in `SL(2, ℤ)`, the first member of Funar's pair of trace
`443`.

See more: funar-torus-bundles-not p.7 -/
def funarA : SL(2, ℤ) :=
  ⟨!![1, 21; 21, 442], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix `B = (106, 189; 189, 337)` in `SL(2, ℤ)`, the second member of Funar's pair of trace
`443`.

See more: funar-torus-bundles-not p.7 -/
def funarB : SL(2, ℤ) :=
  ⟨!![106, 189; 189, 337], by norm_num [Matrix.det_fin_two_of]⟩

end Published2.TorusBundle
