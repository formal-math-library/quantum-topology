/-
The topological vertex and the invariants of the Hopf link.
-/
import Canon.Combinatorics.Young.Kappa
import Canon.SymmetricFunction.PowerSumSpecialization
import Canon.SymmetricFunction.Skew
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.LaurentSeries

/-!
# The topological vertex

Skew Schur functions are evaluated at the sequences `q^(ν+ρ)`, with `i`-th term
`q^(ν_i - i + 1/2)`. Two settings are used. In the field `ℚ(q^(1/2))` the variable of `RatFunc ℚ`
is `q^(1/2)` and the geometric series are summed in closed form. In `ℚ((t))` one has `q = t⁻²` and
the series are the actual sums.

## Main definitions

* `TopologicalVertex.shiftedEval ν`: evaluation at `q^(ν+ρ)` in `ℚ(q^(1/2))`.
* `TopologicalVertex.shiftedEvalSeries ν`: evaluation at `q^(ν+ρ)` in `ℚ((t))`.
* `TopologicalVertex.hopfLinkW`: the invariant `W_(λμ)` of the Hopf link.
* `TopologicalVertex.vertex`, `TopologicalVertex.vertexSeries`: the vertex `C_(λμν)`.
-/

noncomputable section

namespace TopologicalVertex

open SymmetricFunction

/-- The power sum of degree `k` at `q^(ν+ρ)` in closed form, with `x = q^(1/2)`:
`x^k / (x^(2k) - 1)`, the value at `q^ρ`, and a correction for each row of `ν`. -/
def shiftedPowerSum (ν : YoungDiagram) (k : ℕ) : RatFunc ℚ :=
  RatFunc.X ^ k / (RatFunc.X ^ (2 * k) - 1) +
    ∑ i ∈ Finset.range (ν.colLen 0), (RatFunc.X ^ ((k : ℤ) * (2 * ν.rowLen i - 2 * i - 1)) -
      RatFunc.X ^ ((k : ℤ) * (-2 * i - 1)))

/-- Evaluation of symmetric functions at the sequence `q^(ν+ρ)`, whose `i`-th term is
`q^(ν_i - i + 1/2)`, as a homomorphism to `ℚ(q^(1/2))`: it sends `p_k` to
`q^(k/2)/(q^k - 1)` plus the finite sum over `i ≥ 1` of
`q^(k(ν_i - i + 1/2)) - q^(k(-i + 1/2))`.

See more: moop-gromov-witten-donaldson p.24
See more: standard textbooks
See more: maulik-stable-pairs-homfly p.17
Convention: the variable of RatFunc ℚ is q^(1/2) and the geometric series is summed for |q| > 1; the point is q^(ν+ρ) = (q^(ν_i-i+1/2)) of these pages, whereas crystal sources evaluate at q^(-ν-ρ), this point with q inverted. -/
def shiftedEval (ν : YoungDiagram) : MvPolynomial ℕ ℚ →ₐ[ℚ] RatFunc ℚ :=
  specializePowerSum (shiftedPowerSum ν)

/-- The exponents of `t` in the sequence `q^(ν+ρ)`, `q = t⁻²`, rows numbered from `0`. -/
def shiftedExponent (ν : YoungDiagram) (i : ℕ) : ℤ :=
  2 * i + 1 - 2 * ν.rowLen i

/-- The power sum of degree `k` at `q^(ν+ρ)` as a series in `t`: the coefficient of `t^n` is the
number of the indices `i` with `k` times the `i`-th exponent equal to `n`. -/
def shiftedPowerSumSeries (ν : YoungDiagram) (k : ℕ) : LaurentSeries ℚ :=
  HahnSeries.ofSuppBddBelow
    (fun n : ℤ => (Nat.card {i : ℕ // (k : ℤ) * shiftedExponent ν i = n} : ℚ))
    ⟨-(2 * k * ν.rowLen 0), fun n hn => by
      have hne : Nat.card {i : ℕ // (k : ℤ) * shiftedExponent ν i = n} ≠ 0 := fun h =>
        hn (by simp only [h, Nat.cast_zero])
      obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.1 hne).1
      have := ν.rowLen_anti 0 i (Nat.zero_le i)
      rw [← hi, shiftedExponent]
      nlinarith⟩

/-- Evaluation of symmetric functions at the sequence `q^(ν+ρ)` in the field `ℚ((t))`, `q = t⁻²`:
the `i`-th term of the sequence is `t^(2i - 1 - 2ν_i)`, `i ≥ 1`, and a power sum goes to the sum of
the powers of these terms.

See more: moop-gromov-witten-donaldson p.24
See more: standard textbooks
Convention: q^(a/2) is t^(-a), so that the exponents are bounded below and the sums are series in t. -/
def shiftedEvalSeries (ν : YoungDiagram) : MvPolynomial ℕ ℚ →ₐ[ℚ] LaurentSeries ℚ :=
  specializePowerSum (shiftedPowerSumSeries ν)

/-- The leading invariant `W_(λμ) = s_λ(q^ρ) s_μ(q^(λ+ρ))` of the Hopf link coloured by `λ` and
`μ`, in `ℚ(q^(1/2))`.

See more: akmv-topological-vertex p.32
See more: lllz-mathematical-theory-topological p.10
Convention: the closed formula is the definition, not the limit of the invariants of U(N); q has the orientation of the evaluation at q^(ν+ρ). -/
def hopfLinkW (lam μ : YoungDiagram) : RatFunc ℚ :=
  shiftedEval ⊥ (schur ℚ lam) * shiftedEval lam (schur ℚ μ)

/-- The invariant `W_λ = s_λ(q^ρ)` of the unknot coloured by `λ`, in `ℚ(q^(1/2))`.

See more: akmv-topological-vertex p.31
See more: lllz-mathematical-theory-topological p.10 -/
def unknotW (lam : YoungDiagram) : RatFunc ℚ :=
  shiftedEval ⊥ (schur ℚ lam)

/-- The topological vertex `C_(λμν)` in canonical framing, as an element of `ℚ(q^(1/2))`:
`q^((κ_λ+κ_ν)/2) s_(ν')(q^ρ) ∑ s_(λ'/η)(q^(ν+ρ)) s_(μ/η)(q^(ν'+ρ))`, the sum over all partitions
`η`, of which only those contained in `μ` give a non-zero term.

See more: akmv-topological-vertex p.16
See more: Okounkov–Reshetikhin–Vafa, Quantum Calabi–Yau and classical crystals, (3.21)
See more: akmv-topological-vertex p.30
Convention: AKMV's formula of p.30 in skew Schur form and in AKMV's q (tested: that formula, cyclic, C(λ,∅,∅) = W_λ = q^(κ_λ/2) s_(λ')(q^ρ)), so the point is q^(ν+ρ) with prefactor q^(+κ/2); in the crystal variable 1/q the point is q^(-ν-ρ) and every exponent, the prefactor's too, changes sign. -/
def vertex (lam μ ν : YoungDiagram) : RatFunc ℚ :=
  RatFunc.X ^ (lam.kappa + ν.kappa) * shiftedEval ⊥ (schur ℚ ν.transpose) *
    ∑ᶠ η : YoungDiagram,
      shiftedEval ν (skewSchur ℚ lam.transpose η) * shiftedEval ν.transpose (skewSchur ℚ μ η)

/-- The topological vertex `C_(λμν)` in canonical framing, as a Laurent series in `t` with
`q = t⁻²`:
`q^((κ_λ+κ_ν)/2) s_(ν')(q^ρ) ∑ s_(λ'/η)(q^(ν+ρ)) s_(μ/η)(q^(ν'+ρ))`, the sum over all partitions
`η`, of which only those contained in `μ` give a non-zero term.

See more: akmv-topological-vertex p.16
See more: Okounkov–Reshetikhin–Vafa, Quantum Calabi–Yau and classical crystals, (3.21)
See more: akmv-topological-vertex p.30
Convention: q^(a/2) is t^(-a), so it is the expansion of the rational vertex in AKMV's variable q; the formula in skew Schur functions is the definition. -/
def vertexSeries (lam μ ν : YoungDiagram) : LaurentSeries ℚ :=
  HahnSeries.single (-(lam.kappa + ν.kappa)) 1 * shiftedEvalSeries ⊥ (schur ℚ ν.transpose) *
    ∑ᶠ η : YoungDiagram,
      shiftedEvalSeries ν (skewSchur ℚ lam.transpose η) *
        shiftedEvalSeries ν.transpose (skewSchur ℚ μ η)

end TopologicalVertex
