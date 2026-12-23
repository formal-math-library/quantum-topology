/-
The variation of the trace on the special linear group.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The variation of the trace

The trace is an invariant function on the group `SL_n`, and the trace form `(X, Y) ↦ tr (X Y)`
identifies its differentials with elements of the Lie algebra of `SL_n`.

## Main definitions

* `Published3.traceVariation A`: the trace-free part `A - (tr A / n) I` of `A`, which represents the
  differential of the trace at `A`.
-/

open Matrix LieAlgebra.SpecialLinear

namespace Published3

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]

/-- Goldman's variation `F(A) = A - (tr A / n) I` of the trace at an element `A` of `SL_n(K)`: the
element of the Lie algebra `sl_n(K)` for which `tr (F(A) X)` is the derivative at `t = 0` of the
trace of `A exp (t X)`, for every `X` in `sl_n(K)`.  For a representation `φ` and a loop `α` the
element `F(φ(α))` generates the twist flow along `α`.

See more: goldman-invariant-functions p.9; goldman-invariant-functions p.7
Convention: any field `K` of characteristic zero, with the function `tr` and the form `tr (X Y)`; for `K = ℂ` their real parts have the same variation. -/
def traceVariation (A : SpecialLinearGroup n K) : sl n K :=
  ⟨A.1 - (A.1.trace / Fintype.card n) • 1, by
    show (_ : Matrix n n K).trace = 0
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul]
    rcases isEmpty_or_nonempty n with h | h
    · simp
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_self]⟩

end Published3
