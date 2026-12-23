/-
The counit of the positive half of a quantum group.
-/
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry

/-!
# The counit of the positive half of a quantum group

## Main definition

* `Published3.QuantumGroup.PositiveHalf.counit`: the algebra map from the positive half to the
  ground field that sends every generator `θ_i` to zero.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **counit**, or augmentation, of the positive half of the quantum group of a Cartan datum
`C`, the algebra presented by the quantum Serre relations: the homomorphism of algebras to the
ground field `k` that sends every generator `θ_i` to zero.

See more: standard textbooks -/
def PositiveHalf.counit (k : Type*) [Field k] (q : kˣ) {I : Type*} (C : CartanDatum I) :
    PositiveHalf k q C →ₐ[k] k :=
  PositiveHalf.lift k q C (fun _ => 0) fun _ _ _ => by simp [qSerre]

end Published3.QuantumGroup

end
