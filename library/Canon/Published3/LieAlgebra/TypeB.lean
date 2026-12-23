/-
The diagonal Cartan subalgebra of the split odd orthogonal Lie algebra.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The split orthogonal Lie algebra of type `B_n`: Cartan subalgebra, simple roots and coroots

The Lie algebra `so(2n+1)` of the form with the matrix `[2] ⊕ [0, 1; 1, 0]`, Mathlib's
`LieAlgebra.Orthogonal.typeB`, is split: its diagonal matrices `diag(0, x, -x)`, with `x` a vector
of length `n`, form a Cartan subalgebra.

## Main definitions

* `Published3.TypeB.cartanSubalgebra`: the Cartan subalgebra of the diagonal matrices.
* `Published3.TypeB.simpleRoot`: the simple roots, as linear forms on it.
* `Published3.TypeB.simpleCoroot`: the simple coroots, in coordinates.
* `Published3.TypeB.chevalleyH`: the simple coroots as diagonal matrices.
-/

namespace Published3.TypeB

open Matrix LieAlgebra.Orthogonal

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The **diagonal Cartan subalgebra** of the split orthogonal Lie algebra `so(2n+1)` of type `B_n`:
the diagonal matrices that lie in the Lie algebra, which are the matrices `diag(0, x, -x)` if `2` is
no zero divisor.

See more: kirillov-jr-lie-groups-lie-algebras p.125
Convention: over any commutative ring, where the source has `ℂ`, and a Cartan subalgebra where `2` is no zero divisor; the basis vector of weight `0` comes first, not last, and has the square `2`, not `1`, which leaves the diagonal matrices the same up to their order. -/
def cartanSubalgebra : LieSubalgebra R (typeB (Fin n) R) where
  carrier := {a | a.1.IsDiag}
  zero_mem' := isDiag_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c
  lie_mem' {a b} ha hb := by
    have h := (a.1.isDiag_iff_diagonal_diag.mp ha).symm
    have h' := (b.1.isDiag_iff_diagonal_diag.mp hb).symm
    show (a.1 * b.1 - b.1 * a.1).IsDiag
    rw [h, h', diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact (isDiag_diagonal _).sub (isDiag_diagonal _)

variable {n} in
/-- The simple coroots of type `B_n` in the coordinates `ε_1, …, ε_n`: the vector `ε_i - ε_{i+1}`
for `i < n`, and `2 ε_n` for `i = n`.

See more: kirillov-jr-lie-groups-lie-algebras p.125
Convention: the coordinates are elements of any commutative ring; the indices start at `0`. -/
def simpleCoroot (i : Fin n) : Fin n → R :=
  if h : i + 1 < n then Pi.single i 1 - Pi.single ⟨i + 1, h⟩ 1 else Pi.single i 2

variable {n R}

/-- The linear form `e_i` on the diagonal Cartan subalgebra, which sends `diag(0, x, -x)` to the
coordinate `x_i`. -/
def coordinate (i : Fin n) : Module.Dual R (cartanSubalgebra n R) where
  toFun a := a.1.1 (.inr (.inl i)) (.inr (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R)

/-- The simple roots of type `B_n`, as linear forms on the diagonal Cartan subalgebra: the form
`diag(0, x, -x) ↦ x_i - x_{i+1}` for `i < n`, and `diag(0, x, -x) ↦ x_n` for `i = n`.

See more: kirillov-jr-lie-groups-lie-algebras p.125
Convention: over any commutative ring; the indices start at `0`. -/
def simpleRoot (i : Fin n) : Module.Dual R (cartanSubalgebra n R) :=
  if h : i + 1 < n then coordinate i - coordinate ⟨i + 1, h⟩ else coordinate i

variable {R}

/-- The diagonal matrix `diag(0, x, -x)` of a vector `x`, as an element of the diagonal Cartan
subalgebra. -/
def ofCoordinates (x : Fin n → R) : cartanSubalgebra n R :=
  ⟨⟨diagonal (Sum.elim 0 (Sum.elim x (-x))), by
    rw [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, diagonal_transpose]
    ext (i | i | i) (j | j | j) <;> simp [JB, JD, diagonal_mul, mul_diagonal, one_apply]
    all_goals split_ifs with h <;> simp [h]⟩, isDiag_diagonal _⟩

variable (R)

/-- The generators `h_i` of Chevalley of the split orthogonal Lie algebra of type `B_n`, which are
the coroots of the simple roots: the diagonal matrix `diag(0, x, -x)` of the vector `x = ε_i -
ε_{i+1}` for `i < n`, and of `x = 2 ε_n` for `i = n`.

See more: kirillov-jr-lie-groups-lie-algebras p.125
Convention: over any commutative ring; the indices start at `0`. -/
def chevalleyH (i : Fin n) : cartanSubalgebra n R :=
  ofCoordinates (simpleCoroot R i)

end Published3.TypeB
