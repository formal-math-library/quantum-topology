import Canon.RingTheory.FormalGroup.FormalAModule.Curves

noncomputable section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The twisted ghost map `w'_{p,n}` on curves of the law `F` over `ℤ_p` with logarithm
`f(X) = Σ_{i ≥ 0} p⁻ⁱ X^{pⁱ}`: `w'_{p,n}(γ(t)) = pⁿ` times the coefficient of `t^{pⁿ}` in
`f(γ(t))`, written as the integral expression `Σ_{i ≤ n} p^{n-i} · [t^{pⁿ}] γ(t)^{pⁱ}` it expands
to (the terms with `i > n` vanish since `γ(0) = 0`). Defined for every curve; the source's
`w'_{p,n} : 𝒞_p(F; ℤ_p) → ℤ_p` is its restriction to p-typical curves. For `n = 0` it is the
linear coefficient `[t] γ(t)`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, formula (15.4.3).
Catalogue: ht-def-ghost-component-map-witt-style. -/
def curveGhostComponent (n : ℕ) (γ : (hazewinkelLaw p).Curve) : ℤ_[p] :=
  ∑ i ∈ Finset.range (n + 1), (p : ℤ_[p]) ^ (n - i) * PowerSeries.coeff (p ^ n) (γ.toFun 0 ^ p ^ i)

/-- The index
is the source's `n ∈ ℕ ∪ {0}`, unshifted: entry `0` is `w'_{p,0}`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, formula (15.4.3).
Catalogue: ht-def-ghost-component-map-witt-style. -/
def curveGhostMap (γ : (hazewinkelLaw p).Curve) : ℕ → ℤ_[p] :=
  fun n ↦ curveGhostComponent p n γ

end PadicInt
