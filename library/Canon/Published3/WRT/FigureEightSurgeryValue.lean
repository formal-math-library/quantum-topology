/-
The quantum invariants of the integral surgeries on the figure-eight knot, as explicit sums.
-/
import Canon.Published3.JonesFunction.FigureEight
import Canon.WRT.SO3

/-!
# Quantum invariants of surgeries on the figure-eight knot

The Reshetikhin–Turaev invariant of a 3-manifold given by surgery on a knot is a sum over the
colours of the knot.  For the figure-eight knot the coloured Jones polynomials are sums of products,
so that the invariants of its surgeries become explicit double sums.

## Main definition

* `Published3.figureEightSurgeryValue r p`: the double sum for the level `r` and the slope `p`.
-/

open Complex

namespace Published3

/-- The Reshetikhin–Turaev invariant `RT_r(M_p)` at the odd level `r`, by its explicit formula, for
the 3-manifold `M_p` given by surgery with the integral slope `p` on the figure-eight knot:
`(2/r) exp (ε (3/r + (r+1)/4) πi) ∑_{n=0}^{r-2} sin (2(n+1)π/r)² (-A)^{p(n²+2n)} J_{n+1}`, where
`A = exp (πi/r)`, `ε` is the sign of `p`, and `J_N` is the value at `t = A⁴` of the normalised
coloured Jones polynomial
`∑_{k=0}^{N-1} ∏_{i=1}^{k} (t^{(N-i)/2} - t^{-(N-i)/2}) (t^{(N+i)/2} - t^{-(N+i)/2})` of the knot.

See more: chen-yang-volume-conjectures-rt-tv p.15; chen-yang-volume-conjectures-rt-tv p.16
Convention: `r ≥ 3` is meant to be odd; the `i`-th factor of the product is written as `t^N + t^{-N} - t^i - t^{-i}`. -/
noncomputable def figureEightSurgeryValue (r : ℕ) (p : ℤ) : ℂ :=
  let A := _root_.WRT.IsSO3Value.root r
  2 / r * exp (p.sign * (3 / r + (r + 1) / 4) * Real.pi * I) *
    ∑ n ∈ Finset.range (r - 1), ∑ k ∈ Finset.range (n + 1),
      sin (2 * (n + 1) * Real.pi / r) ^ 2 * (((-A) ^ (p * (n ^ 2 + 2 * n)) : ℂˣ) : ℂ) *
        JonesFunction.cyclotomicFactor (A ^ 4) (A ^ (4 * (n + 1))) k

end Published3
