/-
Recursions with polynomial coefficients in `q ^ n` of a sequence.
-/
import Canon.QHolonomic.RecursionIdeal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic

/-!
# Recursions of sequences

* `QHolonomic.IsRecursion q f α`: the operator `∑ α_i(Q) E ^ i` kills the sequence `f`.
-/

namespace QHolonomic

open Polynomial

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The polynomial `α = ∑ α_i(Q) E ^ i` in the shift `E`, with coefficients polynomials in `Q`
written on the left, kills the sequence `f`: `∑ α_i(q ^ n) f (n + i) = 0` for every `n`, a
recursion of `f` with coefficients polynomials in `q ^ n`.

See more: garoufalidis-le-q-holonomic p.3
Convention: the outer variable of `α` is the shift, the inner one `Q`; the zero polynomial counts as a recursion of every sequence. -/
def IsRecursion (q : R) (f : ℕ → M) (α : R[X][X]) : Prop :=
  ∀ n : ℕ, (α.sum fun i c => c.eval (q ^ n) • f (n + i)) = 0

end QHolonomic
