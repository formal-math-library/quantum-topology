import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The parameter of `SU_q(2)` among the free orthogonal quantum groups

Woronowicz's quantum group `SU_q(2)` is the free orthogonal quantum group `O⁺(F)` of an explicit
matrix `F` of size two.

## Main definitions

* `Published.FreeOrthogonal.suqParameter q hq`: the matrix `!![0, 1; -q⁻¹, 0]`.
-/

namespace Published.FreeOrthogonal

/-- The invertible matrix `F = !![0, 1; -q⁻¹, 0]`, for a real number `q ≠ 0`. It satisfies
`F F̄ = -q⁻¹`, and its free orthogonal quantum group `O⁺(F)` is `SU_q(2)`.

See more: bdv-ergodic-coactions-with p.20
Convention: defined for every real `q ≠ 0`; the source takes `|q| ≤ 1`. -/
noncomputable def suqParameter (q : ℝ) (hq : q ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -(q : ℂ)⁻¹, 0] (by simp [hq])

end Published.FreeOrthogonal
