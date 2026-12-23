/-
The matrices `S` and `T` that describe the symmetries of the cyclic quantum dilogarithm.
-/
import Canon.StateIntegral.Dilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The Weil matrices of the cyclic quantum dilogarithm

Let `N > 1` be odd and `ζ = exp (2πi / N)`.  Two `N × N` matrices, with rows and columns numbered by
the residues modulo `N`, satisfy the relations of the generators of `SL(2, ℤ)` up to scalars of
modulus one.  They give the change of the matrix quantum dilogarithm of a tetrahedron under the
permutations of its vertices.

## Main definitions

* `Published2.CyclicDilogarithm.matrixS N`: the matrix `S` with the entries `N ^ (-1/2) ζ ^ (m n)`.
* `Published2.CyclicDilogarithm.matrixT N`: the matrix `T` with the entries `ν ζ ^ (m² / 2)` for
  `m + n = 0`, and `0` elsewhere.
-/

noncomputable section

namespace Published2.CyclicDilogarithm

variable (N : ℕ) [NeZero N]

/-- The **matrix `S`** of the projective representation of `SL(2, ℤ)` on the functions on `ℤ / N`:
its entries are `N ^ (-1/2) ζ ^ (m n)` for `ζ = exp (2πi / N)`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.22 -/
def matrixS : Matrix (ZMod N) (ZMod N) ℂ := fun m n =>
  ((√N)⁻¹ : ℝ) * ZMod.stdAddChar (m * n)

/-- The **matrix `T`** of the projective representation of `SL(2, ℤ)` on the functions on `ℤ / N`:
its entry at `(m, n)` is `ν ζ ^ (m² / 2)` if `m + n = 0`, and `0` otherwise.  Here
`ζ = exp (2πi / N)`, the half is taken modulo `N`, and `ν = g(1) / |g(1)|` for the cyclic
dilogarithm `g(x) = D_N(x; ζ)`.  The inverse matrix is `(matrixT N)⁻¹`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.22
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.18
Convention: `N > 1` is odd in the source, and `1 / 2` is the residue of `(N + 1) / 2`; for even `N`, where `2` has no inverse modulo `N`, the formula with `N / 2 + 1` is kept as a default outside that domain. -/
def matrixT : Matrix (ZMod N) (ZMod N) ℂ := fun m n =>
  if m + n = 0 then
    Complex.cyclicDilog N 1 (ZMod.stdAddChar (1 : ZMod N)) /
        ‖Complex.cyclicDilog N 1 (ZMod.stdAddChar (1 : ZMod N))‖ *
      ZMod.stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * m ^ 2)
  else 0

end Published2.CyclicDilogarithm

end
