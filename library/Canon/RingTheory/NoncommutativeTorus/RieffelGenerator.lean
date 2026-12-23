import Canon.RingTheory.NoncommutativeTorus.Basic

/-!
# Rieffel's generators of the noncommutative torus

For a commutative ring `k` and a unit `t` of `k`, the algebra `QuantumTorus k t` is the
`k`-algebra on two invertible generators `l`, `m` with the single relation
`l * m = t ^ 2 • (m * l)`: the Laurent polynomial form of the noncommutative torus with parameter
`t`.  Rieffel's generators are its normalised monomials
`e_{p,q} = t ^ (-(p * q)) • (l ^ p * m ^ q)`, for integers `p`, `q`.

## Main definition

* `QuantumTorus.rieffelGenerator t p q`: the element `e_{p,q}`.
-/

namespace QuantumTorus

variable {k : Type*} [CommRing k] (t : kˣ)

/-- Rieffel's generator `e_{p,q}` of the noncommutative torus with parameter `t`, for integers `p`
and `q`: the element `t ^ (-(p * q)) • (l ^ p * m ^ q)` of the algebra `QuantumTorus k t` on two
invertible generators `l`, `m` with `l * m = t ^ 2 • (m * l)`.  With this normalisation the
product of two generators is Rieffel's rule `e_{p,q} * e_{r,s} = t ^ (p * s - q * r) • e_{p+r,q+s}`,
whose exponent is the determinant of the matrix with rows `(p, q)` and `(r, s)`.

See more: frohman-gelca-lofaro-a-polynomial p.6; frohman-gelca-lofaro-a-polynomial p.6
Convention: the source takes a nonzero complex number `t`; here `t` is a unit of any commutative ring `k`, and the noncommutative torus is the `k`-algebra presented by two invertible generators `l`, `m` and the relation `l * m = t ^ 2 • (m * l)`, not completed in any norm. -/
noncomputable def rieffelGenerator (p q : ℤ) : QuantumTorus k t :=
  ((t ^ (-(p * q)) : kˣ) : k) • ((l t ^ p * m t ^ q : (QuantumTorus k t)ˣ) : QuantumTorus k t)

end QuantumTorus
