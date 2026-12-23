/-
The R-matrix of quantum `sl₂` on two simple modules, and its inverse, in explicit form.
-/
import Canon.QuantumGroup.QNumber
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic

/-!
# The crossing matrices of quantum `sl₂`

Let `A` be a unit of a commutative ring and `q = A²`.  The quantum group `U_q(sl₂)` has, for every
natural number `N`, the module `V_N` of highest weight `N` with the basis `f₀, …, f_N`, where
`fᵢ = F^(i) f₀` is the image of the highest weight vector under the divided power
`F^(i) = Fⁱ / [i]!`.  A crossing of two strands that carry `V_N` and `V_M` acts through the
R-matrix

`R = q^(H ⊗ H / 2) ∑ₖ q^(k (k - 1) / 2) (q - q⁻¹)^k / [k]! E^k ⊗ F^k`

or through its inverse.  This file writes out the entries of both, without division.

## Main definitions

* `Published3.SlTwoCrossing.coeff A ε k`: the coefficient of `E^(k) ⊗ F^(k)`.
* `Published3.SlTwoCrossing.cartanExponent ε N M i j`: the exponent of `A` by which the Cartan part
  acts.
* `Published3.SlTwoCrossing.matrix A ε N M`: the matrix of `R`, for `ε = 1`, and of `R⁻¹`, for
  `ε = -1`, on `V_N ⊗ V_M`.
-/

namespace Published3.SlTwoCrossing

variable {R : Type*} [CommRing R]

/-- The coefficient of `E^(k) ⊗ F^(k)` in the R-matrix of quantum `sl₂` at `q = A²`, without its
Cartan part, for `ε = 1`, and in the inverse of the R-matrix for `ε = -1`; here
`E^(k) = E^k / [k]!` and `F^(k) = F^k / [k]!` are the divided powers.  It is
`q^(k (k - 1) / 2) (q - q⁻¹)^k [k]!` for `ε = 1`, and the same with `q⁻¹` in the place of `q` for
`ε = -1`.

See more: egno-tensor-categories p.217
See more: habiro-unified-wrt p.11 -/
def coeff (A : Rˣ) (ε : ℤˣ) (k : ℕ) : R :=
  (((A ^ 2) ^ (ε : ℤ) : Rˣ) : R) ^ k.choose 2 *
    ((((A ^ 2) ^ (ε : ℤ) : Rˣ) : R) - (((A ^ 2) ^ (-(ε : ℤ)) : Rˣ) : R)) ^ k *
      QuantumGroup.qFactorial (A ^ 2) k

/-- The exponent `e` such that the Cartan part `q^(H ⊗ H / 2)` of the R-matrix of quantum `sl₂` at
`q = A²`, for `ε = 1`, or its inverse, for `ε = -1`, multiplies the vector `fᵢ ⊗ fⱼ` of `V_N ⊗ V_M`
by `A^e`: the vector `fᵢ` has the weight `N - 2 i` and `fⱼ` the weight `M - 2 j`, and `e` is the
product of the two weights with the sign `ε`.

See more: egno-tensor-categories p.217 -/
def cartanExponent (ε : ℤˣ) (N M i j : ℕ) : ℤ :=
  ε * (((N : ℤ) - 2 * i) * ((M : ℤ) - 2 * j))

/-- The matrix of the R-matrix of quantum `sl₂` at `q = A²`, for `ε = 1`, and of its inverse, for
`ε = -1`, on the tensor product `V_N ⊗ V_M` of the modules of highest weights `N` and `M`, in the
basis of the vectors `fᵢ ⊗ fⱼ` with `fᵢ = F^(i) f₀`.  The entry in row `(i', j')` and column
`(i, j)` is the coefficient of `f_i' ⊗ f_j'` in the image of `fᵢ ⊗ fⱼ`.  It vanishes unless
`i' = i - k` and `j' = j + k` for some `k ≥ 0`, and is then the product of

* the coefficient of `E^(k) ⊗ F^(k)`,
* the coefficients `[N - i' choose k]` and `[j' choose k]` of the images of `fᵢ` under `E^(k)` and
  of `fⱼ` under `F^(k)`, and
* the power of `A` by which the Cartan part acts, on the image `f_i' ⊗ f_j'` for `R`, where the
  Cartan part stands on the left, and on `fᵢ ⊗ fⱼ` for `R⁻¹`, where its inverse stands on the right.

See more: egno-tensor-categories p.217
See more: murakami-murakami-colored-jones-volume p.5
Convention: the basis is that of the divided powers, and no flip follows; the second source prints the matrix for `ε = 1` and `M = N` followed by the flip, in the basis of the vectors `A ^ (-i ^ 2) f_{N - i}`. -/
def matrix (A : Rˣ) (ε : ℤˣ) (N M : ℕ) :
    Matrix (Fin (N + 1) × Fin (M + 1)) (Fin (N + 1) × Fin (M + 1)) R :=
  fun p' p =>
    if p'.1 ≤ p.1 ∧ (p'.1 : ℕ) + p'.2 = p.1 + p.2 then
      ((A ^ (if ε = 1 then cartanExponent ε N M p'.1 p'.2 else cartanExponent ε N M p.1 p.2) :
          Rˣ) : R) *
        coeff A ε (p.1 - p'.1) * QuantumGroup.qBinomial (A ^ 2) (N - p'.1) (p.1 - p'.1) *
          QuantumGroup.qBinomial (A ^ 2) p'.2 (p.1 - p'.1)
    else 0

end Published3.SlTwoCrossing
