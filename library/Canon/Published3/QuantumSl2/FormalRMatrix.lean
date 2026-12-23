/-
The two factors of the universal R-matrix of `U_h(sl₂)`, and the tensor powers of this algebra
modulo a power of `h`.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided
import Canon.Lemmas.Hadic.Truncation.Basic

/-!
# The universal R-matrix of `U_h(sl₂)` factor by factor

The universal R-matrix of `U_h(sl₂)` is a product `D Θ`. The factor `D` is an exponential in the
generators `H`, and `Θ` is a series in `x = F ⊗ E`, with coefficients in `ℚ⟦h⟧`. In degree `k` of
`h` the second factor is a polynomial in `x`, so computations are done modulo a power of `h`.

## Main definitions

* `Published3.QuantumSl2.TruncatedTensorPower n N`: the `n`-th tensor power of `U_h(sl₂)` modulo
  `h ^ N`.
* `Published3.QuantumSl2.formalCartanFactor i j`: the factor `D = exp ((h / 4) H ⊗ H)`, in the
  tensor factors `i` and `j`.
* `Published3.QuantumSl2.thetaSeries x`: the series `Θ` at an element `x` of a `ℚ`-algebra.
-/

namespace Published3.QuantumSl2

open PowerSeries _root_.QuantumSl2

/-- The `n`-th tensor power of `U_h(sl₂)` modulo `h ^ N`: the quotient of the completed tensor power
by the multiples of `h ^ N`. It is the tensor product of `n` copies of `U_h(sl₂) / h ^ N` over
`ℚ⟦h⟧ / h ^ N`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.7
Convention: for `n = 2` it is the term of index `N` in the projective limit of the passage, at `V = W = U_h(sl₂)`. -/
abbrev TruncatedTensorPower (n N : ℕ) : Type :=
  Hadic.Truncation ℚ (TensorPower n) N

/-- The **Cartan factor** `exp ((h / 4) H_i H_j)` of the universal R-matrix of `U_h(sl₂)`, in the
factors `i` and `j` of the completed `n`-th tensor power.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.11
Convention: `D` of the page is the case `n = 2`, `i = 0`, `j = 1`; the formula is also used for `i = j`. -/
noncomputable def formalCartanFactor {n : ℕ} (i j : Fin n) : TensorPower n :=
  RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord i j (1 / 4))

/-- The **quasi-R-matrix** `Θ = ∑ₘ cₘ x ^ m` of `U_h(sl₂)` as a series in an element `x`, sorted by
the powers of `h`. Here `cₘ = v ^ (m (m - 1) / 2) (v - v⁻¹) ^ m / [m]!` with `v = exp (h / 2)`. As
`cₘ` is a multiple of `h ^ m`, the coefficient of `h ^ k` is a polynomial in `x` of degree `k`.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.11
Convention: `x` is an element of any `ℚ`-algebra; the sum of the page is the value at `x = F ⊗ E`. -/
noncomputable def thetaSeries {A : Type*} [Ring A] [Algebra ℚ A] (x : A) : A⟦X⟧ :=
  mk fun k => ∑ m ∈ Finset.range (k + 1), coeff k (thetaCoeff m) • x ^ m

end Published3.QuantumSl2
