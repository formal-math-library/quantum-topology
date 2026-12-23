/-
The trivial representation of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Canon.Published3.QuantumGroup.WeightRep

/-!
# The trivial representation

A Hopf algebra acts on the ground ring through its counit.  For a quantum group this is the trivial
representation `Published3.QuantumGroup.WeightRep.trivial D k q`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

variable (D k q) in
/-- The **trivial representation** of the quantum group of a root datum: the module `k`, all of it
of weight `0`, on which every `E_i` and every `F_i` acts by zero.  It is the unit object of the
tensor product of weight representations.

See more: egno-tensor-categories p.109
See more: egno-tensor-categories p.120 -/
def trivial : WeightRep D k q where
  V := k
  weight := singleDegree k k 0
  iSupIndep_weight := iSupIndep_singleDegree k k 0
  iSup_weight := iSup_singleDegree k k 0
  E _ := 0
  F _ := 0
  E_mem _ _ _ _ := zero_mem _
  F_mem _ _ _ _ := zero_mem _
  lie_self i x v hv := by
    by_cases hx : x = 0
    · rw [hx, map_zero, qInt_zero, zero_smul, sub_self]
    · rw [eq_zero_of_mem_singleDegree k _ hx hv, smul_zero, map_zero, sub_self]
  lie_of_ne _ _ _ := rfl
  serre_E _ _ _ := by simp [qSerre]
  serre_F _ _ _ := by simp [qSerre]

/-- The element `K_μ` acts on the trivial representation as the identity. -/
theorem trivial_K (μ : X →+ ℤ) : (trivial D k q).K μ = 1 :=
  (trivial D k q).linearMap_ext fun x v hv => by
    rw [(trivial D k q).K_apply μ hv, Module.End.one_apply]
    by_cases hx : x = 0
    · rw [hx, map_zero, zpow_zero, Units.val_one, one_smul]
    · have h0 : v = (0 : k) := eq_zero_of_mem_singleDegree k k hx hv
      rw [h0]
      exact smul_zero (A := k) _

end Published3.QuantumGroup.WeightRep

end
