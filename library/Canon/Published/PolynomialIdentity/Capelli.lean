import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# The Capelli polynomials

The Capelli polynomial of order `n` is the polynomial
`∑ σ, sign σ • y₀ * x_{σ 0} * y₁ * x_{σ 1} * y₂ * ⋯ * x_{σ (n - 1)} * yₙ` in the noncommuting
variables `x₀, …, xₙ₋₁` and `y₀, …, yₙ`. It is linear and alternating in the `x`, so it vanishes on
every algebra of dimension less than `n`; on the `k × k` matrices over a field it vanishes exactly
when `k ^ 2 < n`.

## Main definitions

* `Published.PolynomialIdentity.capelliMap R y`: the values of the Capelli polynomial on an
  `R`-algebra for fixed `y`, as an alternating map in the `x`.
* `Published.PolynomialIdentity.capelli n`: the Capelli polynomial of order `n`, in the free
  algebra over `ℤ`.
-/

namespace Published.PolynomialIdentity

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}

/-- The Capelli polynomial of order `n` as an alternating map on an algebra `A`. For fixed elements
`y₀, …, yₙ` of `A` it sends `x₀, …, xₙ₋₁` to the sum over all permutations `σ` of the indices of
`sign σ • y₀ * x_{σ 0} * y₁ * x_{σ 1} * y₂ * ⋯ * x_{σ (n - 1)} * yₙ`.

See more: standard textbooks
Convention: every product begins and ends with some `y`; authors who leave out the first or the last of these have this map with `1` in its place. -/
noncomputable def capelliMap (y : Fin (n + 1) → A) : A [⋀^Fin n]→ₗ[R] A :=
  MultilinearMap.alternatization ((LinearMap.mulLeft R (y 0)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R n A).compLinearMap fun i => LinearMap.mulRight R (y i.succ)))

/-- The Capelli polynomial of order `n`, a polynomial with integer coefficients in the noncommuting
variables `xᵢ = Sum.inl i` for `i < n` and `yᵢ = Sum.inr i` for `i ≤ n`: the value at these variables
of the alternating map `Published.PolynomialIdentity.capelliMap`.

See more: standard textbooks
Convention: every product begins and ends with a variable `y`; authors who leave out the first or the last of these have this polynomial with `1` in its place. -/
noncomputable def capelli (n : ℕ) : FreeAlgebra ℤ (Fin n ⊕ Fin (n + 1)) :=
  capelliMap ℤ (fun i => FreeAlgebra.ι ℤ (Sum.inr i)) fun i => FreeAlgebra.ι ℤ (Sum.inl i)

end Published.PolynomialIdentity
