/-
Distinguished simple roots of the basic classical Lie superalgebras and their Gram matrices.
-/
import Canon.Published2.ClassicalRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Distinguished simple roots and their Gram matrices

The roots of `sl(m|n)` and `osp(m|2n)` are written by orthogonal vectors `ε_i` of square length `1`
and `δ_j` of square length `-1`.  A distinguished system of simple roots has a single odd root.  Its
Gram matrix is the symmetric Cartan matrix of the Lie superalgebra.

## Main definitions

* `Published2.SuperRootSystem.simpleRootA w`: the vectors `w_i - w_{i+1}`.
* `Published2.SuperRootSystem.simpleRootD w`: these vectors, and `w_{n-1} + w_n` as the last one.
* `Published2.SuperRootSystem.gram s α`: the Gram matrix of vectors `α_i` in coordinates.
* `Published2.SuperRootSystem.gramSl a b`: the Gram matrix of `sl(a+1|b+1)`.
* `Published2.SuperRootSystem.gramOspTwo n`: the Gram matrix of `osp(2|2n)`.
* `Published2.SuperRootSystem.gramOspEven m n`: the Gram matrix of `osp(2m|2n)`.
* `Published2.SuperRootSystem.gramGThree`: the Gram matrix of `G(3)`.
-/

namespace Published2.SuperRootSystem

open ClassicalRoots

variable {M : Type*} [AddCommGroup M]

/-- The **simple roots of type `A`** in a frame `w` of `r + 1` vectors: the differences
`w_i - w_{i+1}` of consecutive vectors.  For a frame made of the `ε_i` and the `δ_j` in any order
these are simple roots of a special linear Lie superalgebra.

See more: standard textbooks -/
def simpleRootA {r : ℕ} (w : Fin (r + 1) → M) (i : Fin r) : M :=
  w i.castSucc - w i.succ

/-- The **simple roots of type `D`** in a frame `w` of `n` vectors: the differences `w_i - w_{i+1}`
of consecutive vectors and, as the last root, the sum `w_{n-1} + w_n` of the last two vectors.  For
a frame of the `δ_j` followed by at least two `ε_i` these are the distinguished simple roots of
`osp(2m|2n)`.

See more: standard textbooks
Convention: the frame has at least two vectors, numbered from 0; for a single vector the value is twice it. -/
def simpleRootD {n : ℕ} (w : Fin n → M) (i : Fin n) : M :=
  if h : (i : ℕ) + 1 < n then w i - w ⟨i + 1, h⟩ else w ⟨i - 1, by omega⟩ + w i

/-- The **Gram matrix** of vectors `α_i` with integer coordinates in an orthogonal frame whose
vectors have the square lengths `s_k`.

See more: standard textbooks -/
def gram {ι : Type*} {n : ℕ} (s : Fin n → ℤ) (α : ι → Fin n → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ∑ k, s k * α i k * α j k

/-- The Gram matrix of the distinguished simple roots of **`sl(a+1|b+1)`**: the consecutive
differences of `ε_0, …, ε_a, δ_0, …, δ_b`.  Only the root `ε_a - δ_0`, with the number `a`, is odd.

See more: standard textbooks
Convention: `(ε_i, ε_i) = 1` and `(δ_j, δ_j) = -1`, as for the supertrace. -/
def gramSl (a b : ℕ) : Matrix (Fin (a + b + 1)) (Fin (a + b + 1)) ℤ :=
  gram (fun k => if (k : ℕ) ≤ a then 1 else -1) (simpleRootA fun k => Pi.single k 1)

/-- The Gram matrix of the distinguished simple roots of **`osp(2|2n)`**, of type `C(n+1)`: the
differences `ε - δ_1`, `δ_1 - δ_2`, …, `δ_{n-1} - δ_n` and the root `2δ_n`.  Only the first root,
with the number `0`, is odd.

See more: standard textbooks
Convention: `(ε, ε) = 1` and `(δ_j, δ_j) = -1`, and `n` is positive. -/
def gramOspTwo (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  gram (fun k => if k = 0 then 1 else -1) (simpleRootC fun k => Pi.single k 1)

/-- The Gram matrix of the distinguished simple roots of **`osp(2m|2n)`**, of type `D(m,n)`: the
consecutive differences of `δ_1, …, δ_n, ε_1, …, ε_m` and the root `ε_{m-1} + ε_m`.  Only the root
`δ_n - ε_1`, with the number `n - 1`, is odd.  The Dynkin diagram is a chain with a fork at its end.

See more: standard textbooks
Convention: `(ε_i, ε_i) = 1` and `(δ_j, δ_j) = -1`; there are at least two `ε_i` and one `δ_j`, as for `m = 1` the type is `C(n+1)`. -/
def gramOspEven (m n : ℕ) : Matrix (Fin (n + m)) (Fin (n + m)) ℤ :=
  gram (fun k => if (k : ℕ) < n then -1 else 1) (simpleRootD fun k => Pi.single k 1)

/-- The Gram matrix of the distinguished simple roots of the exceptional Lie superalgebra
**`G(3)`**: the odd isotropic root `δ + ε_1` and the even roots `ε_2` and `ε_3 - ε_2`, a short and a
long root of `G₂`.

See more: standard textbooks
Convention: `ε_1 + ε_2 + ε_3 = 0`, `(ε_i, ε_j) = 1 - 3 δ_ij` and `(δ, δ) = 2`. -/
def gramGThree : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 1, -2, 3; 0, 3, -6]

end Published2.SuperRootSystem
