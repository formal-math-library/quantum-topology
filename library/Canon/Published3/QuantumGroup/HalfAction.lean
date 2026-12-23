/-
The actions of the two halves of a quantum group on its weight representations.
-/
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry
import Canon.Published3.QuantumGroup.WeightRep

/-!
# The halves of a quantum group acting on a weight representation

The algebra with the generators `θ_i` and the quantum Serre relations is the positive half `U⁺` of a
quantum group, with `θ_i` for `E_i`, and also its negative half `U⁻`, with `θ_i` for `F_i`.  So it
acts in two ways on a weight representation.

## Main definitions

* `Published3.QuantumGroup.WeightRep.positiveAction M`: the action with `θ_i ↦ E_i`.
* `Published3.QuantumGroup.WeightRep.negativeAction M`: the action with `θ_i ↦ F_i`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- The **action of the positive half** `U⁺` of a quantum group on a weight representation `M`: the
homomorphism from `U⁺` to the algebra of endomorphisms of `M` that sends the generator `θ_i` to the
operator `E_i` of `M`.

See more: khovanov-lauda-iii p.7
Convention: the restriction of a representation of the source's quantum group `U` along `x ↦ x⁺`, for weight representations over any field and at any unit `q`. -/
def positiveAction (M : WeightRep D k q) : PositiveHalf k q C →ₐ[k] Module.End k M.V :=
  PositiveHalf.lift k q C M.E M.serre_E

/-- The **action of the negative half** `U⁻` of a quantum group on a weight representation `M`: the
homomorphism to the algebra of endomorphisms of `M` that sends the generator `θ_i` to the operator
`F_i` of `M`.  As an algebra with generators and relations `U⁻` is the same as the positive half.

See more: khovanov-lauda-iii p.7
Convention: the restriction of a representation of the source's quantum group `U` along `x ↦ x⁻`, for weight representations over any field and at any unit `q`. -/
def negativeAction (M : WeightRep D k q) : PositiveHalf k q C →ₐ[k] Module.End k M.V :=
  PositiveHalf.lift k q C M.F M.serre_F

end Published3.QuantumGroup.WeightRep

end
