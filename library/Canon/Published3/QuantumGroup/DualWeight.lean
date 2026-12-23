/-
The weight spaces of the dual of a weight representation of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRep
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The weights of functionals on a weight representation

A functional on a weight representation has the weight `x` when it vanishes on the vectors of all
weights other than `-x`, so that the group-like element `K_μ`, which acts on functionals through its
antipode `K_(-μ)`, multiplies it by `q ^ ⟨μ, x⟩`.

## Main definition

* `Published3.QuantumGroup.WeightRep.dualWeight M x`: the functionals of weight `x`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

namespace WeightRep

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The **weight space** of weight `x` of the dual of a weight representation: the functionals that
vanish on the weight spaces of all weights other than `-x`.

See more: standard textbooks -/
def dualWeight (M : WeightRep D k q) (x : X) : Submodule k (Module.Dual k M.V) :=
  (⨆ y ≠ -x, M.weight y).dualAnnihilator

/-- A functional has weight `x` when it vanishes on the vectors of all weights other than `-x`. -/
theorem mem_dualWeight {M : WeightRep D k q} {x : X} {f : Module.Dual k M.V} :
    f ∈ M.dualWeight x ↔ ∀ y ≠ -x, ∀ v ∈ M.weight y, f v = 0 := by
  simp only [dualWeight, Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf,
    Submodule.mem_dualAnnihilator]

end WeightRep

end Published3.QuantumGroup

end
