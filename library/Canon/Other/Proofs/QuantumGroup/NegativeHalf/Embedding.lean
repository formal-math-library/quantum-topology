import Canon.Other.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.QuantumGroup.Basic

/-!
# The map of `f` to the quantum group
-/

noncomputable section

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)

/-- The homomorphism `f → U_q` with `θ_i ↦ F_i`, whose image is the negative part `U⁻`.


-/
def toQuantumGroup : NegativeHalf D →ₐ[RatFunc ℚ] QuantumGroup R qVar :=
  lift QuantumGroup.F fun _ _ h => QuantumGroup.quantumSerre_F h

@[simp] lemma toQuantumGroup_theta (i : I) :
    toQuantumGroup R (theta i) = QuantumGroup.F i :=
  lift_theta _ _ i

lemma range_toQuantumGroup :
    (toQuantumGroup R).range = QuantumGroup.negativePart R qVar := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using induction with
    | algebraMap r =>
      change toQuantumGroup R _ ∈ _
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | theta i =>
      change toQuantumGroup R _ ∈ _
      rw [toQuantumGroup_theta]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | mul a b ha hb =>
      change toQuantumGroup R _ ∈ _
      rw [map_mul]
      exact Subalgebra.mul_mem _ ha hb
    | add a b ha hb =>
      change toQuantumGroup R _ ∈ _
      rw [map_add]
      exact Subalgebra.add_mem _ ha hb
  · rintro _ ⟨i, rfl⟩
    exact ⟨theta i, toQuantumGroup_theta R i⟩

end Canon.NegativeHalf

end
