/-
The signature defects of a lens space.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The signature defects of a lens space

The numbers by which Casson and Gordon show that most of the algebraically slice twist knots are
not slice: the double branched cover of such a knot is a lens space.

## Main definitions

* `Published3.lensSpaceDefect p q k`: the signature defect of `L(p, q)` at the `k`-th character.
-/

namespace Published3

/-- The **signature defect** `σ_k` of the lens space `L(p, q)`, the quotient of the 3-sphere by the
rotation `(z, w) ↦ (ζ z, ζ ^ q w)` with `ζ = exp (2πi/p)`: the number
`(2 / p) ∑ cot (π l / p) cot (π l q / p) sin² (π l k / p)`, the sum running over `0 < l < p`.

By the `G`-signature theorem it is `sign W - sign_k W' - 2 [F]² k (p - k) / p²` for `0 < k < p` and
every cyclic cover `W' → W` of 4-manifolds, branched along a surface `F` with rotation by `ζ` about
it, that is the covering of `L(p, q)` by the sphere on the boundary; `sign_k` is the signature on
the classes of `H₂(W'; ℂ)` that the rotation multiplies by `ζ ^ k`.

See more: lisca-lens-spaces-rational p.2
Convention: the page has `p = m²` and `k = m r`, with the factor `sin² (π l r / m)`; here `p` and `k` are any. `L(p, q)` has the orientation of the sphere; for the other one the sign changes. -/
noncomputable def lensSpaceDefect (p : ℕ) (q k : ℤ) : ℝ :=
  2 / p * ∑ l ∈ Finset.Ico 1 p, Real.cot (l * Real.pi / p) * Real.cot (l * q * Real.pi / p) *
    Real.sin (l * k * Real.pi / p) ^ 2

end Published3
