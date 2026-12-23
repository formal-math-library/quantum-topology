/-
The monodromy matrix of a vertex model.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The monodromy matrix of a vertex model

One line of a vertex model, the auxiliary line, crosses `k` other lines, the sites. The weights of
the crossings are the matrix entries of the L-operators of the sites. Their ordered product is the
monodromy matrix; its trace over the auxiliary line is the transfer matrix of the model.

## Main definitions

* `Published3.monodromyMatrix w`: the monodromy matrix of the weights `w`.
-/

namespace Published3

variable {α β R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R] {k : ℕ}

/-- The **monodromy matrix** of a row of `k` sites with the L-operators `w 0, …, w (k - 1)`. The
L-operator `w i` acts on the auxiliary space, with the basis `α`, and on the space of the site `i`,
with the basis `β`; the monodromy matrix is the product `w (k - 1) ⋯ w 1 · w 0` on the auxiliary
space and the spaces of all sites. So its entry from `(a, x)` to `(a', x')` is the weight of an
auxiliary line that enters in the state `a`, crosses the sites `0, …, k - 1` in this order, changing
their states from `x` to `x'`, and leaves in the state `a'`: the sum over the states of the line
between the crossings of the product of the weights of the crossings.

See more: standard notion (L. D. Faddeev, How the algebraic Bethe ansatz works for integrable models)
Convention: a matrix acts on columns, so the first index is the state after and the second the state before; the site `0` is crossed first; the L-operators may differ from site to site (inhomogeneous models); the spectral parameter is part of `w`. -/
def monodromyMatrix (w : Fin k → Matrix (α × β) (α × β) R) :
    Matrix (α × (Fin k → β)) (α × (Fin k → β)) R :=
  .of fun after before => ∑ c : Fin (k + 1) → α with c 0 = before.1 ∧ c (Fin.last k) = after.1,
    ∏ i, w i (c i.succ, after.2 i) (c i.castSucc, before.2 i)

end Published3
