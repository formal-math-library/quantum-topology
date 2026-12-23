/-
Subrepresentations of weight representations of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRep

/-!
# Subrepresentations of weight representations

A subrepresentation of a weight representation of a quantum group is a submodule that is graded by
the weights and stable under the operators `E_i` and `F_i`.

## Main definition

* `Published3.QuantumGroup.WeightRep.Subrepresentation M`: the subrepresentations of `M`.
-/

universe u

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

/-- A **subrepresentation** of a weight representation `M` of a quantum group: a submodule `N` of
`M` that is the sum of the submodules `N ∩ M_x` of its vectors of weight `x` and that the operators
`E_i` and `F_i` send into itself.

See more: andersen-jantzen-soergel p.24
Convention: the submodules of weight modules; the source has the modules over a finite-dimensional quantum group, graded by their weights. -/
@[ext]
structure Subrepresentation (M : WeightRep D k q) extends Submodule k M.V where
  /-- The submodule is the sum of its intersections with the weight spaces. -/
  le_iSup : toSubmodule ≤ ⨆ x, toSubmodule ⊓ M.weight x
  /-- The submodule is stable under the `E_i`. -/
  E_mem : ∀ i, ∀ v ∈ toSubmodule, M.E i v ∈ toSubmodule
  /-- The submodule is stable under the `F_i`. -/
  F_mem : ∀ i, ∀ v ∈ toSubmodule, M.F i v ∈ toSubmodule

end WeightRep

end Published3.QuantumGroup
