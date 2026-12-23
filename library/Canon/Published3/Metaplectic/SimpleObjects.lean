/-
The simple objects of SO(N)₂ for odd N: highest weights and quantum dimensions.
-/
import Canon.Metaplectic.FusionRules
import Mathlib.Analysis.Real.Sqrt

/-!
# The simple objects of `SO(N)₂`

For odd `N = 2 r + 1 > 1` the simple objects of the modular category `SO(N)₂` are labelled by the
highest weights in the alcove of the quantum group of `so_N`.  The labels of the library,
`Metaplectic.Label`, are `1`, `Z`, `Y_1, …, Y_r` and the two `X`.

* `Published3.metaplecticWeight`: the highest weight of a simple object.
* `Published3.IsSpinorObject`: the simple objects of odd degree, which are the two objects `X`.
* `Published3.metaplecticDimension`: the quantum dimension of a simple object.
-/

namespace Published3

open Metaplectic

variable {N : ℕ} {hN : Odd N}

/-- The **highest weight** of a simple object of `SO(N)₂`, for `N = 2 r + 1`, as a vector in the
standard orthonormal basis of the weights of `so_N`.  The object `1` has the weight `0`, the object
`Z` the weight `(2, 0, …, 0)`, the object `Y_i` the weight `(1, …, 1, 0, …, 0)` with `i` entries
`1`, and the two objects `X` have the weights `(1/2, …, 1/2)` and `(3/2, 1/2, …, 1/2)`.

See more: naidu-rowell-finiteness-property p.6
Convention: the entries are counted from zero; for `N = 3`, where the source has the weights of `so_3`, the fundamental weight is `1/2`, so these are the weights `0`, `4`, `2`, `1` and `3` of `sl_2`. -/
def metaplecticWeight : Label N hN → Fin ((N - 1) / 2) → ℚ
  | .one, _ => 0
  | .Z, l => if (l : ℕ) = 0 then 2 else 0
  | .Y i _, l => if (l : ℕ) < i then 1 else 0
  | .X a, l => 1 / 2 + if (l : ℕ) = 0 then (a : ℕ) else 0

/-- The simple object `x` of `SO(N)₂` lies in the part of degree `1` of the faithful grading of the
category by `ℤ/2`: it is one of the two objects `X`.  The objects `1`, `Z` and `Y_i` have degree
`0`.

See more: naidu-rowell-finiteness-property p.7 -/
def IsSpinorObject (x : Label N hN) : Prop :=
  ∃ a, x = .X a

/-- The **quantum dimension** of a simple object of `SO(N)₂`: it is `1` for the objects `1` and `Z`,
it is `2` for the objects `Y_i`, and `√N` for the two objects `X`.

See more: ardonne-cheng-rowell-wang-metaplectic p.3 -/
noncomputable def metaplecticDimension : Label N hN → ℝ
  | .one => 1
  | .Z => 1
  | .Y _ _ => 2
  | .X _ => √N

end Published3
