/-
The flow of the standard linear vector field of a Morse chart.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Dynamics.Flow

/-!
# The standard linear flow

In a Morse chart of index `k` a gradient-like vector field is the linear field that negates the
first `k` coordinates. Its flow shrinks these coordinates exponentially and stretches the others.

## Main definition

* `Published2.Morse.standardFlow k`: this flow on `ℝⁿ`.
-/

noncomputable section

namespace Published2.Morse

/-- The **standard linear flow of index `k`** on `ℝⁿ`: in the time `t` it multiplies the first `k`
of the `n` coordinates by `e^{-t}` and the others by `e^t`. For `0 < k < n` the origin is a saddle
of this flow.

See more: standard textbooks
Convention: for `k > n` all `n` coordinates shrink, as for `k = n`. -/
def standardFlow {n : ℕ} (k : ℕ) : Flow ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun t v := WithLp.toLp 2 fun i => Real.exp (if (i : ℕ) < k then -t else t) * v i
  cont' := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs <;> fun_prop
  map_add' s t v := by
    ext i
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    split_ifs <;> ring_nf
  map_zero' v := by
    ext i
    simp

end Published2.Morse
