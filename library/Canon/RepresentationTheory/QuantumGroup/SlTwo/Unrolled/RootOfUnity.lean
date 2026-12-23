import Canon.RepresentationTheory.QuantumGroup.SlTwo.Unrolled
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

namespace QuantumSl2

/-- The quantum `sl(2)` algebra `U_q^H sl(2)` of BCGP at `q = e^{π√−1/r}`, for an integer
`r ≥ 2`: the `ℂ`-algebra on the generators `E, F, K, K⁻¹, H` (`Unrolled.gen`) with the relations
`HK = KH`, `H` commuting with `K⁻¹`, `[H, E] = 2E`, the commutator `[H, F]`, further relations
among `K`, `K⁻¹`, `E`, `F`, and `[E, F] = (K − K⁻¹)/(q − q⁻¹)`, that is `Unrolled ℂ (qRootUnit r)`.
Reading of `ℂ(q)`-algebra: `q = e^{π√−1/r}` is a number, the field `ℂ(q)` is `ℂ`, and the
scalars are `ℂ`. Differences from the source: the parity condition on `r` imposed in the source
is not a hypothesis here; the definition is the same for every `r ≥ 2`. `H` is a generator in its
own right: `K = q^H` is not a relation of the algebra (it is a clause of the source's
definition of a weight module).
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
abbrev UqHsl2 (r : ℕ) [r.AtLeastTwo] : Type := Unrolled ℂ (qRootUnit r)

end QuantumSl2
