import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde


noncomputable section

open Finset

open scoped Kronecker

namespace ColoredJones

def halfRoot (N : ℕ) : ℂˣ :=
  Units.mk0 (AkutsuDeguchiOhtsuki.sPow N 1) (Complex.exp_ne_zero _)

end ColoredJones

namespace QuantumSl2

/-- The quantum group `U_q(sl(2, ℂ))` at `s = exp(π√-1/N)`: the `ℂ`-algebra on generators
`E`, `F`, `kHalf`, `kHalfInv` (`X`, `Y`, `K`, `K⁻¹`) with the relations of `QuantumSl2.HalfRel`
at the parameter `s`: `K K⁻¹ = K⁻¹ K = 1`, `K X = s X K`, `K Y = s⁻¹ Y K` and
`(s - s⁻¹) (X Y - Y X) = K² - K⁻²`. -/
abbrev UqAtRoot (N : ℕ) : Type := UqTilde (ColoredJones.halfRoot N)

/-- The class in `UqAtRoot N` of one of the four generators. -/
def UqAtRoot.gen (N : ℕ) (g : HalfLetter) : UqAtRoot N := UqTilde.gen _ g

/-- The class in `UqAtRoot N` of a noncommutative polynomial in the four generators. -/
def UqAtRoot.mk (N : ℕ) (a : FreeAlgebra ℂ HalfLetter) : UqAtRoot N :=
  RingQuot.mkAlgHom ℂ _ a

end QuantumSl2

namespace ColoredJones

def rangeIndicator (N : ℕ) (n : ℤ) : ℂ :=
  (Set.Ico (0 : ℤ) N).indicator 1 n

def matrixW (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vandermonde fun i => (halfRoot N : ℂ) ^ (2 * (i : ℕ))

def matrixD (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => (halfRoot N : ℂ) ^ ((N - 1) * (i : ℕ))

def transformRMatrix (N : ℕ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((matrixW N)⁻¹ ⊗ₖ (matrixW N)⁻¹) * (1 ⊗ₖ (matrixD N)⁻¹) * R * (1 ⊗ₖ matrixD N) *
    (matrixW N ⊗ₖ matrixW N)

def jonesRMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun ij kl =>
    let i : ℕ := ij.1; let j : ℕ := ij.2; let k : ℕ := kl.1; let l : ℕ := kl.2
    let s : ℂ := halfRoot N
    let fact : ℕ → ℂ := balancedFactorial (halfRoot N)
    ∑ n ∈ range (min (N - 1 - i) j + 1),
      (if l = i + n then 1 else 0) * (if k = j - n then 1 else 0) *
        ((s - s⁻¹) ^ n * fact (i + n) * fact (N - 1 + n - j) /
          (fact n * fact i * fact (N - 1 - j))) *
        AkutsuDeguchiOhtsuki.sPow N
          (2 * ((i : ℂ) - ((N : ℂ) - 1) / 2) * ((j : ℂ) - ((N : ℂ) - 1) / 2) -
            n * ((i : ℂ) - j) - n * (n + 1) / 2)

def transformedJonesRMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  transformRMatrix N (jonesRMatrix N)

def quantumSum (N : ℕ) (α β : ℤ) : ℂ :=
  ∑ i ∈ range N, (halfRoot N : ℂ) ^ (β * i) * balancedBinomial (halfRoot N) (α + i) i

def quantumAltSum (N α : ℕ) (β : ℤ) : ℂ :=
  ∑ i ∈ range (α + 1), (-1) ^ i * (halfRoot N : ℂ) ^ (β * i) * balancedBinomial (halfRoot N) α i

end ColoredJones
