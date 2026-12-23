/-
The operator trace over the last factors of a tensor power, weighted by an enhancement: the operator
of a tangle some of whose strands are closed.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi

namespace Published3.YangBaxter

variable {R I : Type*} [CommSemiring R] [Fintype I] {n k : ℕ}

/-- The operator that is left of an operator `f` on `n + k` strands when its last `k` strands are
**closed**, the `t`-th of them with the endomorphism `μ t`: the trace over the last `k` factors of
`f ∘ (id ⊗ μ₁ ⊗ ⋯ ⊗ μ_k)`, an operator on the first `n` strands. Every strand carries the same free
module with basis `I`, so that `f` is a matrix with rows and columns indexed by the families of
`n + k` basis elements. For `n = 1` and an operator `f` that comes from a braid this is the
invariant of the tangle with one open strand that is obtained by closing all strands of the braid
but the first; its diagonal entries are the values of the tangle at the labels of this strand. For
`n = 0` it is the trace of `f ∘ (μ₁ ⊗ ⋯ ⊗ μ_k)`.

See more: murakami-murakami-colored-jones-volume p.3
Convention: the source closes all strands but the first, with one `μ` for all of them and a normalising factor, which is left out here; the column of a matrix is the image of a basis vector. -/
def closeStrands (μ : Fin k → Matrix I I R) (f : Matrix (Fin (n + k) → I) (Fin (n + k) → I) R) :
    Matrix (Fin n → I) (Fin n → I) R :=
  Matrix.of fun a b => ∑ x : Fin k → I, ∑ y : Fin k → I,
    f (Fin.append a x) (Fin.append b y) * ∏ t, μ t (y t) (x t)

end Published3.YangBaxter
