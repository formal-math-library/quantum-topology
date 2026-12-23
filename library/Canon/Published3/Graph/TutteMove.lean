/-
The moves of the Tutte plane that come from thickening and stretching the edges of a graph.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Moves of the Tutte plane

Replace each edge of a graph by `k` parallel edges, or by a path of `k` edges.  The value of the
Tutte polynomial of the new graph at a point `(a, b)` is, up to a simple factor, the value for the
old graph at another point of the same hyperbola `(x - 1) (y - 1) = q`.  In this way the problem of
evaluating the polynomial at one point reduces to the problem at another.

## Main definitions

* `Published3.TutteMove p q`: thickening or stretching leads from the point `p` to the point `q`.
-/

namespace Published3

/-- The **moves of the Tutte plane** over a field.  The `k`-thickening of graphs leads from `(a, b)`
to `(1 + (a - 1) / (1 + b + ⋯ + b ^ (k - 1)), b ^ k)`, and the `k`-stretching, which replaces each
edge by a path of `k` edges, leads from `(a, b)` to
`(a ^ k, 1 + (b - 1) / (1 + a + ⋯ + a ^ (k - 1)))`, in both cases provided that the denominator is
not zero.  The moves stay on the hyperbola `(x - 1) (y - 1) = q`.

See more: standard notion (Goldberg and Jerrum, Inapproximability of the Tutte polynomial, arXiv:cs/0605140,
Section 3, equation (6) (after Jaeger, Vertigan and Welsh, 1990))
Convention: for any field, classically the complex numbers; `k ≥ 1` follows from the condition on the denominator. -/
inductive TutteMove {K : Type*} [Field K] : K × K → K × K → Prop
  /-- The move of the `k`-thickening. -/
  | thicken (k : ℕ) (a b : K) (h : ∑ i ∈ Finset.range k, b ^ i ≠ 0) :
    TutteMove (a, b) (1 + (a - 1) / ∑ i ∈ Finset.range k, b ^ i, b ^ k)
  /-- The move of the `k`-stretching. -/
  | stretch (k : ℕ) (a b : K) (h : ∑ i ∈ Finset.range k, a ^ i ≠ 0) :
    TutteMove (a, b) (a ^ k, 1 + (b - 1) / ∑ i ∈ Finset.range k, a ^ i)

end Published3
