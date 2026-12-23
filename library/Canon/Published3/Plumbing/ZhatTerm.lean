import Canon.GukovManolescu.Zhat
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The terms of the lattice sum for the q-series of a plumbing

## Main definitions

* `Published3.zhatTerm Γ τ l`: the term at the lattice vector `l` of the sum that gives the q-series
  `Ẑ` of the plumbing graph `Γ` at `q = exp (2πiτ)`.
-/

namespace Published3

/-- The **term of the lattice sum** for the q-series `Ẑ` of a plumbing graph `Γ` at the vector `l`,
at `q = exp (2πiτ)`: the product over the vertices `v` of the coefficient of `z ^ (l v)` in the
principal value of `(z - 1/z) ^ (2 - deg v)`, times the power of `q` with the quadratic exponent
`(3σ - ∑ m_v) / 4 - (l, M⁻¹ l) / 4`.  For a negative definite tree, `Ẑ_a (q)` is the sum of the
terms at the vectors `l = a + 2 M n`.

See more: gukov-manolescu-two-variable-series p.18 ; murakami-proof-conjecture-gukov p.5
Convention: `q ^ e` is `exp (2πi e τ)`; the sign `(-1)^π` of the whole sum, which is `1` for negative definite graphs, is not part of the term; meant for weakly negative definite trees: for a graph with a singular matrix `M`, outside that domain, the inverse is read as `0`. -/
noncomputable def zhatTerm {s : ℕ} (Γ : Plumbing.Graph s) (τ : ℂ) (l : Fin s → ℤ) : ℂ :=
  (∏ v, (Plumbing.vertexCoeff (Γ.degree v) (l v) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (Γ.zhatExponent l : ℂ) * τ)

end Published3
