/-
The quantum torus of a lattice with a bilinear form, with its distinguished basis.
-/
import Canon.Skein.QuantumTorus

/-!
# Based quantum tori

The based quantum torus of a lattice `L` with a skew-symmetric form `Λ` is the algebra over the
Laurent polynomials in `q ^ (1/2)` that is free on symbols `X^e`, `e ∈ L`, with the product
`X^e X^f = q ^ (Λ(e, f) / 2) X^(e + f)`. In general, for a commutative ring `k`, a unit `ω` of
`k` and a group `E` with an integer form, the quantum torus `T_ω(E)` is the `k`-algebra free on
symbols `[x]`, `x ∈ E`, with the product `[x] [y] = ω ^ (x, y) [x + y]`; the based quantum
torus is the case of the ring of Laurent polynomials and of its variable.

## Main definitions

* `Skein.BasedQuantumTorus k ω form`: the algebra `T_ω(E)`.
* `Skein.BasedQuantumTorus.X ω form x`: the element `[x]` of its distinguished basis.
-/

namespace Skein

/-- The **quantum torus** `T_ω(E)` of an additive commutative group `E` with a biadditive form
`(·, ·) : E × E → ℤ`, over a commutative ring `k` with a unit `ω`: the `k`-algebra whose module
is free on symbols `[x]`, `x ∈ E`, the group algebra of `E`, with the product
`[x] [y] = ω ^ (x, y) [x + y]`, extended bilinearly. The **based quantum torus** `T(Λ)` of a
lattice `L` with a skew-symmetric form `Λ` is the case of the ring `ℤ[q^{±1/2}]` of Laurent
polynomials in `q ^ (1/2)` and of its unit `ω = q ^ (1/2)`: it is free on the distinguished basis
`X^e`, `e ∈ L`, and `X^e X^f = q ^ (Λ(e, f) / 2) X^(e + f)`.

See more: berenstein-zelevinsky-quantum-cluster p.8
See more: korinman-stated-skein-survey p.17
Convention: the exponent of `ω` in `X x * X y` is the value of the form, so that `q ^ (1/2)` is the unit `ω`; `E` is any additive commutative group with a biadditive integer form, where the sources take a lattice with a skew-symmetric form; this is `Skein.QuantumTorus`, `X` being `Skein.BasedQuantumTorus.X`. -/
def BasedQuantumTorus (k : Type*) [CommRing k] (ω : kˣ) {E : Type*} [AddCommGroup E]
    (form : E →+ E →+ ℤ) : Type _ :=
  QuantumTorus k ω form
deriving Ring, Algebra k

/-- The element `[x]` of the distinguished basis of the quantum torus, written `X^x` in the
based quantum torus of a lattice. -/
noncomputable def BasedQuantumTorus.X {k : Type*} [CommRing k] (ω : kˣ) {E : Type*}
    [AddCommGroup E] (form : E →+ E →+ ℤ) (x : E) : BasedQuantumTorus k ω form :=
  QuantumTorus.e _ _ x

end Skein
