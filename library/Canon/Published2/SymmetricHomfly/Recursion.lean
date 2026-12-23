import Mathlib.Algebra.Polynomial.Basic

/-!
# Recursions of the symmetrically coloured HOMFLY-PT invariants of two knots

The HOMFLY-PT invariants of a knot coloured by the symmetric powers form a sequence `P`. With the
operators `(x P) n = q ^ (2 n) P n` and `(y P) n = P (n + 1)` its recursions are polynomials in `y`
whose coefficients are polynomials in `x`.

## Main definitions

* `Published2.SymmetricHomfly.unknotRecursion a q`: the recursion of the unknot.
* `Published2.SymmetricHomfly.trefoilRecursion a q`: the recursion of the right-handed trefoil.
-/

noncomputable section

namespace Published2.SymmetricHomfly

open Polynomial

variable {R : Type*} [CommRing R]

/-- The **recursion of the unknot**, of order one: the operator `(1 - q² x) y - a⁻¹ q (1 - a² x)`
kills the HOMFLY-PT invariants of the unknot coloured by the symmetric powers. At `q = 1` it is the
`Q`-deformed A-polynomial of the unknot, `Q = a²`.

See more: aganagic-vafa-large-n-duality p.10
Convention: `q²` and `a²` are `q` and `Q` of the source, and its relation between the terms `n - 1` and `n` is the one between `n` and `n + 1` here; the outer variable is the shift `y`, the inner one `x`, written on the left of it. -/
def unknotRecursion (a q : Rˣ) : R[X][X] :=
  C (1 - C ((q : R) ^ 2) * X) * X - C (C (↑a⁻¹ * (q : R)) * (1 - C ((a : R) ^ 2) * X))

/-- The **recursion of the right-handed trefoil**, of order two: the operator kills the HOMFLY-PT
invariants of this knot, with framing zero, coloured by the symmetric powers. At `q = 1` it is the
`Q`-deformed A-polynomial of the knot, `Q = a²`.

See more: gll-colored-homflypt-function p.6
Convention: `a`, `x` and `y` are `x`, `M²` and `L` of the source. Its printed coefficients `a₀`, `a₁`, `a₂` belong to the invariants times `(a³ q⁻⁶) ^ n`, not to those of framing zero; those of framing zero need the coefficients `a⁻³ a₀`, `q⁻⁶ a₁`, `a³ q⁻¹² a₂`, which stand here. -/
def trefoilRecursion (a q : R) : R[X][X] :=
  let a := C a
  let q := C q
  let x : R[X] := X
  C (a * (a ^ 2 * x - 1) * (q ^ 6 * a ^ 2 * x ^ 2 - 1)) +
    C (q * (q ^ 4 * a ^ 2 * x ^ 2 - 1) *
      (q ^ 8 * a ^ 4 * x ^ 4 - q ^ 4 * a ^ 4 * x ^ 3 + q ^ 2 * a ^ 4 * x ^ 2 + a ^ 4 * x ^ 2 -
        q ^ 6 * a ^ 2 * x ^ 2 - q ^ 2 * a ^ 2 * x ^ 2 - a ^ 2 * x + 1)) * X -
    C (q ^ 6 * a ^ 5 * x ^ 3 * (q ^ 4 * x - 1) * (q ^ 2 * a ^ 2 * x ^ 2 - 1)) * X ^ 2

end Published2.SymmetricHomfly
