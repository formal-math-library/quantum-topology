/-
The invariant vectors of a weight representation of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRep

/-!
# Invariant vectors of a weight representation

A vector of a representation of a quantum group is invariant when the quantum group acts on it
through the counit.  In a weight representation these are the vectors of weight `0` that all `E_i`
and all `F_i` send to `0`.

## Main definition

* `Published3.QuantumGroup.WeightRep.invariants M`: the submodule of the invariant vectors.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The submodule of the **invariant vectors** of a weight representation `M`: the vectors of weight
`0` that every `E_i` and every `F_i` sends to `0`.

See more: standard notion (the vectors on which a quantum group acts through its counit: Habiro and Lê, Unified
quantum invariants for integral homology spheres associated with simple Lie algebras,
arXiv:1503.03549, Section 2.3)
Convention: an invariant vector has weight `0`, which is more than being fixed by all `K_μ` if these do not separate the weights, as when `q` is a root of unity. -/
def invariants (M : WeightRep D k q) : Submodule k M.V :=
  M.weight 0 ⊓ ⨅ i, LinearMap.ker (M.E i) ⊓ LinearMap.ker (M.F i)

/-- A vector is invariant when it has weight `0` and the `E_i` and the `F_i` send it to `0`. -/
theorem mem_invariants {M : WeightRep D k q} {v : M.V} :
    v ∈ M.invariants ↔ v ∈ M.weight 0 ∧ ∀ i, M.E i v = 0 ∧ M.F i v = 0 :=
  and_congr_right' (Submodule.mem_iInf _)

end Published3.QuantumGroup.WeightRep

end
