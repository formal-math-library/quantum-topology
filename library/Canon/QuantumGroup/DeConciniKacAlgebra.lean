/-
The De Concini–Kac quantum algebra at a root of unity.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.RootLattice

/-!
# The De Concini–Kac quantum algebra at a root of unity

The quantized enveloping algebra of a root system is presented over `ℚ(v)` by generators `E_α`,
`F_α`, `K_α`, `K_α⁻¹`, one of each for every simple root `α`, and the relations of Lusztig's
presentation.  De Concini and Kac specialise the variable naively: at a root of unity `ζ` of a
field `k` their algebra is presented over `k` by the same generators and the same relations,
with `ζ` written for `v`.  No divided powers are adjoined: in quantum `sl₂` at a primitive cube
root of unity, for instance, the cube of `E` is central and not zero.

## Main definitions

* `QuantumGroup.DeConciniKacAlgebra C k ζ`: the De Concini–Kac quantum algebra at `ζ`, for a
  Cartan datum `C`, a field `k` and a unit `ζ` of `k`.
* `QuantumGroup.DeConciniKacAlgebra.E`, `QuantumGroup.DeConciniKacAlgebra.F`,
  `QuantumGroup.DeConciniKacAlgebra.K`, `QuantumGroup.DeConciniKacAlgebra.Kinv`: its generators.
-/

namespace QuantumGroup

variable {I : Type*} (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)

/-- The **De Concini–Kac quantum algebra** at `ζ`: the algebra over the field `k` presented by
generators `E_i`, `F_i`, `K_i`, `K_i⁻¹`, one of each for every simple root `α_i`, subject to
the defining relations of the quantized enveloping algebra over `ℚ(v)` with `ζ` in the place of
`v`.  With `ζ_i = ζ ^ d_i`, for the symmetrizers `d_i` of the Cartan matrix `(a_ij)`, these are

* the `K_i` commute with one another and `K_i K_i⁻¹ = K_i⁻¹ K_i = 1`;
* `K_i E_j K_i⁻¹ = ζ_i ^ a_ij E_j` and `K_i F_j K_i⁻¹ = ζ_i ^ (-a_ij) F_j`;
* `E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (ζ_i - ζ_i⁻¹)`;
* the quantum Serre relations between `E_i` and `E_j`, and between `F_i` and `F_j`, for
  `i ≠ j`, with the quantum binomial coefficients taken at `ζ_i`.

It is the algebra `Uq` at the parameter `ζ` whose torus is the root lattice: `E_i` and `F_i` are
its generators `Uq.E` and `Uq.F`, and `K_i` and `K_i⁻¹` are its torus elements `Uq.K` at `α_i` and
at `-α_i`; they are `DeConciniKacAlgebra.E`, `DeConciniKacAlgebra.F`, `DeConciniKacAlgebra.K`
and `DeConciniKacAlgebra.Kinv`.

See more: andersen-jantzen-soergel p.17
See more: andersen-jantzen-soergel p.17
Convention: any Cartan datum, field `k`, unit `ζ` (source: a root system, `k = ℚ(ζ)`, `ζ` of order `p > 1` prime to the non-zero Cartan entries); the torus generators are `K_μ`, `μ` in the root lattice, `K_0 = 1`, `K_μ K_ν = K_(μ + ν)`; if `ζ_i = ζ_i⁻¹` (not in the source), `1 / (ζ_i - ζ_i⁻¹)` is `0`. -/
def DeConciniKacAlgebra : Type _ :=
  Uq k ζ (RootDatum.rootLattice C)

namespace DeConciniKacAlgebra

noncomputable instance instRing : Ring (DeConciniKacAlgebra C k ζ) := by
  delta DeConciniKacAlgebra; infer_instance

noncomputable instance instAlgebra : Algebra k (DeConciniKacAlgebra C k ζ) := by
  delta DeConciniKacAlgebra; infer_instance

/-- The generator `E_i` of the De Concini–Kac quantum algebra. -/
noncomputable def E (i : I) : DeConciniKacAlgebra C k ζ :=
  Uq.E k _ _ i

/-- The generator `F_i` of the De Concini–Kac quantum algebra. -/
noncomputable def F (i : I) : DeConciniKacAlgebra C k ζ :=
  Uq.F k _ _ i

/-- The generator `K_i` of the De Concini–Kac quantum algebra: the torus element of the simple
root `α_i`. -/
noncomputable def K (i : I) : DeConciniKacAlgebra C k ζ :=
  Uq.K k _ _ (Finsupp.single i 1)

/-- The generator `K_i⁻¹` of the De Concini–Kac quantum algebra: the torus element of `-α_i`. -/
noncomputable def Kinv (i : I) : DeConciniKacAlgebra C k ζ :=
  Uq.K k _ _ (-Finsupp.single i 1)

end DeConciniKacAlgebra

end QuantumGroup
