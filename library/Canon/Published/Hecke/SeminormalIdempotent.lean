import Canon.Published.Hecke.JucysMurphy
import Canon.Published.Hecke.QuantumInteger
import Canon.Published.Young.TableauOfSize
import Mathlib.LinearAlgebra.Lagrange

/-!
# The seminormal idempotents of the Hecke algebras of type `A`

For a generic parameter `q` the Jucys–Murphy elements `L_0, …, L_{n - 1}` of the Hecke algebra with
the relation `(T - q) (T + 1) = 0` are simultaneously diagonalisable in every representation. Their
joint eigenvalues are the lists of the quantum integers of the contents of the cells of the standard
Young tableaux with `n` cells. The projections to the joint eigenspaces are polynomials in the
Jucys–Murphy elements. They are orthogonal primitive idempotents with the sum `1`.

## Main definitions

* `Published.Hecke.contentProjection q k c`: the projection to the eigenspace of `L_k` for the
  quantum integer `[c]_q`.
* `Published.Hecke.seminormalIdempotent q t`: the seminormal idempotent of a standard Young tableau
  `t`.
-/

noncomputable section

namespace Published.Hecke

variable {K : Type*} [Field K] (q : K) [Invertible q] {n : ℕ}

/-- The projection to the eigenspace of the Jucys–Murphy element `L_k` for the quantum integer
`[c]_q`, in the Hecke algebra with the relation `(T - q) (T + 1) = 0` for a generic `q`: the product
of the quotients `(L_k - [d]_q) / ([c]_q - [d]_q)` over all integers `d ≠ c` with `|d| ≤ k`. It is
the value at `L_k` of the Lagrange interpolation polynomial that is `1` at `[c]_q` and `0` at the
other quantum integers `[d]_q`.

See more: standard textbooks
Convention: strands are numbered from 0; the integers `d` with `|d| ≤ k` are the possible contents of the cell with the number `k` of a standard tableau, and `0` for `k = 1, 2`, where its factor changes nothing. If `[c]_q = [d]_q` for one of them, which happens for no generic `q`, the value is 0. -/
def contentProjection (k : Fin n) (c : ℤ) : HeckeAlgebraB K (q - 1) q n :=
  Polynomial.aeval (jucysMurphy (q - 1) q k)
    (Lagrange.basis (Finset.Icc (-k : ℤ) k) (quantumInteger q) c)

/-- The *seminormal idempotent* of a standard Young tableau `t` with `n` cells, in the Hecke algebra
on `n` strands with the relation `(T - q) (T + 1) = 0` for a generic `q`: the product over all
strands `k` of the projections to the eigenspaces of the Jucys–Murphy elements `L_k` for the quantum
integers of the contents of the cells with the numbers `k`.

See more: standard textbooks
Convention: strands and the numbers of the cells start at 0; the factors commute. -/
def seminormalIdempotent (t : Young.TableauOfSize n) : HeckeAlgebraB K (q - 1) q n :=
  (List.ofFn fun k => contentProjection q k (Young.content (t.filling.1.symm k))).prod

end Published.Hecke
