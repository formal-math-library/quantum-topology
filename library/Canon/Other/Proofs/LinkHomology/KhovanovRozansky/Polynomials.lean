import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Polynomials of the sl(n) edge factorizations

The potential is a sum of `(n + 1)`-st powers. At an arc from `y` to `x` the difference of the
powers is divided by `x - y`; at a wide edge with outgoing `x₁, x₂` and incoming `x₃, x₄` the
difference of the power sums is split along `x₁ + x₂ - x₃ - x₄` and `x₁ x₂ - x₃ x₄`. The divided
differences are given by recursions, so they make sense in every commutative ring.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {R : Type*} [CommRing R]

/-- The power sum of two quantities as a polynomial in their sum `s` and product `p`:
`powerSum (x + y) (x * y) m = x ^ m + y ^ m`. For `m = n + 1` it is the source's `g`.

-/
def powerSum (s p : R) : ℕ → R
  | 0 => 2
  | 1 => s
  | m + 2 => s * powerSum s p (m + 1) - p * powerSum s p m

/-- The difference of `powerSum s p m` and `powerSum t p m` divided by `s - t`. -/
def powerSumDiffSum (s t p : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | m + 2 => powerSum s p (m + 1) + t * powerSumDiffSum s t p (m + 1) -
      p * powerSumDiffSum s t p m

/-- The difference of `powerSum t p m` and `powerSum t q m` divided by `p - q`. -/
def powerSumDiffProd (t p q : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | m + 2 => t * powerSumDiffProd t p q (m + 1) - powerSum t p m -
      q * powerSumDiffProd t p q m

/-- `π`: the quotient of `x ^ (n + 1) - y ^ (n + 1)` by `x - y`, the sum of `x ^ k * y ^ (n - k)`.

-/
def arcPolynomial (n : ℕ) (x y : R) : R := ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)

/-- `u₁` of a wide edge: `g (x₁ + x₂, x₁ x₂) - g (x₃ + x₄, x₁ x₂)` divided by
`x₁ + x₂ - x₃ - x₄`.

-/
def wideEdgeFirst (n : ℕ) (x₁ x₂ x₃ x₄ : R) : R :=
  powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (n + 1)

/-- `u₂` of a wide edge: `g (x₃ + x₄, x₁ x₂) - g (x₃ + x₄, x₃ x₄)` divided by
`x₁ x₂ - x₃ x₄`.

-/
def wideEdgeSecond (n : ℕ) (x₁ x₂ x₃ x₄ : R) : R :=
  powerSumDiffProd (x₃ + x₄) (x₁ * x₂) (x₃ * x₄) (n + 1)

/-- The quotient of `u₁ + x₁ u₂ - π₂₃` by `x₁ - x₄`, for the power sums of exponent `m`. -/
def crossCoeff (x₁ x₂ x₃ x₄ : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | m + 2 => (x₃ + x₄) * crossCoeff x₁ x₂ x₃ x₄ (m + 1) - x₃ * x₄ * crossCoeff x₁ x₂ x₃ x₄ m -
      x₂ ^ m + (x₁ - x₃) * powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) m

/-- The map `χ₀` from the pair of arcs `x₄ → x₁`, `x₃ → x₂` to the wide edge, as the two
matrices `U₀`, `U₁` of the even and of the odd part, in the bases `(∅, ab)` and `(a, b)` of the
two Koszul factorizations.


-/
def chiZero (n : ℕ) (x₁ x₂ x₃ x₄ : R) : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![!![x₁ - x₃, 0; crossCoeff x₁ x₂ x₃ x₄ (n + 1), 1], !![x₁, -x₃; -1, 1]]

/-- The map `χ₁` from the wide edge to the pair of arcs, as the two matrices `V₀`, `V₁` of the
even and of the odd part.


-/
def chiOne (n : ℕ) (x₁ x₂ x₃ x₄ : R) : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; -crossCoeff x₁ x₂ x₃ x₄ (n + 1), x₁ - x₃], !![1, x₃; 1, x₁]]

end Canon.LinkHomology.KhovanovRozansky
