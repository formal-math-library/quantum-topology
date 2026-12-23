/-
The normalisation scalars of the non-semisimple invariants of closed 3-manifolds.
-/
import Canon.CGP.ZInvariant

/-!
# Normalisation scalars

At a root of unity `q = e^{iπ/r}` the non-semisimple invariant of a closed decorated 3-manifold is
`δ ^ n · η ^ b₀ · λ ^ b₁` times the product of the surgery invariants of its components, where `n`
is the weight of the manifold and `b₀`, `b₁` are its first Betti numbers.

## Main definitions

* `Published2.NonSemisimple.eta r`: the scalar `η`.
* `Published2.NonSemisimple.delta r`: the scalar `δ`.
-/

noncomputable section

namespace Published2.NonSemisimple

/-- The scalar `η = 1 / (r √r')` at the root of unity `q = e^{iπ/r}`, where `r' = r` for odd `r` and
`r' = r / 2` for even `r`: the factor which the invariant `Z` has for every connected component.

See more: bcgp-non-semisimple-tqft p.9 -/
def eta (r : ℕ) : ℂ :=
  CGP.eta r

/-- The scalar `δ = q^{-3/2} e^{-i(s+1)π/4}` at the root of unity `q = e^{iπ/r}`, where `s` is the
remainder of `r` modulo `4`: the factor by which the invariant `Z` changes when the weight grows by
one. It is `λ Δ₊`, and the inverse of `λ Δ₋`.

See more: bcgp-non-semisimple-tqft p.9
Convention: the source has no `r` divisible by `4`; there the formula is read with `s = 0`. -/
def delta (r : ℕ) : ℂ :=
  CGP.qPow r (-3 / 2) * Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4))

end Published2.NonSemisimple

end
