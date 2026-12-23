/-
The two embeddings of the positive half of a quantum group, given by generators and relations.
-/
import Canon.Published3.QuantumGroup.PositiveHalf

/-!
# The positive half inside the quantum group

Both the generators `E_i` and the generators `F_i` of a quantum group satisfy the quantum Serre
relations.  So the algebra that these relations present maps to the quantum group in two ways.

## Main definitions

* `Published3.QuantumGroup.PositiveHalf.toPos k q R`: the map with `θ_i ↦ E_i`.
* `Published3.QuantumGroup.PositiveHalf.toNeg k q R`: the map with `θ_i ↦ F_i`.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup

variable (k : Type*) [Field k] (q : kˣ) {I : Type*} {C : CartanDatum I} {Λ : Type*}
  [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- The algebra homomorphism `x ↦ x⁺` from the positive half, given by its generators `θ_i` and the
quantum Serre relations, to the quantum group `U`, with `θ_i ↦ E_i`.  It is injective, with image
the positive part `U⁺` of `U`.

See more: khovanov-lauda-iii p.7
Convention: over any field and for any unit `q`, where the source has `ℚ(q)`; for any lattice data. -/
def toPos : PositiveHalf k q C →ₐ[k] Uq k q R :=
  Uq.serreToE k q R

/-- The algebra homomorphism `x ↦ x⁻` from the positive half, given by its generators `θ_i` and the
quantum Serre relations, to the quantum group `U`, with `θ_i ↦ F_i`.  It is injective, with image
the negative part `U⁻` of `U`.

See more: khovanov-lauda-iii p.7
Convention: over any field and for any unit `q`, where the source has `ℚ(q)`; for any lattice data. -/
def toNeg : PositiveHalf k q C →ₐ[k] Uq k q R :=
  Uq.serreToF k q R

end Published3.QuantumGroup.PositiveHalf

end
