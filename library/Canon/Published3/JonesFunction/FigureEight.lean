import Canon.QuantumGroup.QNumber
import Canon.Topology.Knot.ColoredJones.TwoVariable

/-!
# Habiro's cyclotomic factors and the figure-eight knot

The coloured Jones function of a knot is a combination of the products
`σ_k = ∏_{i=1}^{k} (x + x⁻¹ - q^i - q^{-i})` at `x = q^n`, with coefficients that do not depend on
the colour `n`. For the figure-eight knot all coefficients are `1`.

## Main definitions

* `Published3.JonesFunction.cyclotomicFactor q x k`: the product `σ_k`.
* `Published3.JonesFunction.figureEight t`: the coloured Jones function of the figure-eight knot.
-/

namespace Published3.JonesFunction

variable {R : Type*} [CommRing R]

/-- Habiro's cyclotomic factor `σ_k = ∏_{i=1}^{k} (x + x⁻¹ - q^i - q^{-i})`, for units `q` and `x`
of a commutative ring: the element that a knot's two-variable coloured Jones invariant is expanded
in. At `x = q^n` it is the factor of the `k`-th term in the cyclotomic expansion of the coloured
Jones polynomial of colour `n`.

See more: habiro-unified-wrt p.24; garoufalidis-le-asymptotics-colored-jones p.10 -/
noncomputable def cyclotomicFactor (q x : Rˣ) (k : ℕ) : R :=
  (ColoredJones.sigma q k).eval ((x : R) + ((x⁻¹ : Rˣ) : R))

/-- The coloured Jones function of the figure-eight knot with framing `0`: for every integer `n`
the value `J(n) = [n] ∑_{k < |n|} ∏_{j=1}^{k} (t^{4n} + t^{-4n} - t^{4j} - t^{-4j})`, where
`[n] = (t^{2n} - t^{-2n}) / (t² - t⁻²)` is the value of the unknot. For `n ≥ 1` it is the invariant
of the knot coloured by the `n`-dimensional irreducible representation of `sl₂`, and
`J(-n) = -J(n)`.

See more: berest-samuelson-double-affine-hecke p.40; garoufalidis-characteristic-deformation p.9
Convention: `t` is any unit of a commutative ring, with `q = t⁴` for the variable `q` of the second source, and the unknot has the value `[n]`, as in the first. -/
noncomputable def figureEight (t : Rˣ) (n : ℤ) : R :=
  QuantumGroup.qInt (t ^ 2) n *
    ∑ k ∈ Finset.range n.natAbs, cyclotomicFactor (t ^ 4) (t ^ (4 * n)) k

end Published3.JonesFunction
