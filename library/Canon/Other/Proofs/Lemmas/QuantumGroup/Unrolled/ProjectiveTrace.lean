import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The projective modules and their trace

Tensoring with a module keeps projectivity, so every typical module is projective and the
projective modules are the ideal of the typical ones. A modified trace on them is fixed by its
values at the typical modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A tensor product with a projective module on the left is projective. -/
theorem projective_tensor (P X : UnrolledWeightModule r) [Projective P] :
    Projective (P ⊗ X) := by
  have : (tensorRight (Xᘁ : UnrolledWeightModule r)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (tensorRightAdjunction (Xᘁ : UnrolledWeightModule r) ((Xᘁ : UnrolledWeightModule r)ᘁ))
  exact (tensorRightAdjunction X (Xᘁ : UnrolledWeightModule r)).map_projective P ‹_›

/-- The ideal of the typical modules consists of projective modules. -/
theorem projective_of_generated {P : UnrolledWeightModule r}
    (h : rightIdealGeneratedBy (idealGenerator r) P) : Projective P := by
  obtain ⟨X, ⟨R⟩⟩ := h
  have : Projective (idealGenerator r) :=
    projective_highestWeightModule fun n h => by simpa using congrArg Complex.im h
  have := projective_tensor (idealGenerator r) X
  exact R.projective

/-- Typical modules are projective. -/
theorem projective_of_iso_typical {V : UnrolledWeightModule r} {α : ℂ}
    (hα : α ∈ typicalParameters r) (e : V ≅ highestWeightModule r α) : Projective V :=
  projective_of_generated (generated_of_isTypical hα e)

/-- A modified trace on the projective modules with value `d(α)` on every typical `V_α` is the
projective trace. -/
theorem eq_projectiveTrace {t : ∀ P : UnrolledWeightModule r, Projective P → ((P ⟶ P) →ₗ[ℂ] ℂ)}
    (ht : IsModifiedTrace ℂ (fun P : UnrolledWeightModule r => Projective P) t)
    (hd : ∀ α ∈ typicalParameters r, ∀ h : Projective (highestWeightModule r α),
      t (highestWeightModule r α) h (𝟙 _) = modifiedDim r α) :
    t = projectiveTrace r := by
  funext P hP
  have hJ : rightIdealGeneratedBy (idealGenerator r) (idealGenerator r) :=
    generated_highestWeightModule I_mem_typicalParameters
  have h := eq_smul isAmbidextrous_idealGenerator
    (t := fun Q hQ => t Q (projective_of_generated hQ))
    ⟨fun _ _ g h => ht.cyclic _ _ g h, fun _ _ f => ht.right_partial _ _ f,
      fun _ _ f => ht.left_partial _ _ f⟩ hJ P (generated_of_projective P)
  rw [hd _ I_mem_typicalParameters] at h
  exact h

end Canon.UnrolledWeightModule
