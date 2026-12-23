/-
Tests for the modified trace on projective weight modules.
-/
import Canon.CGP.ModifiedDim.Sanity
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Published2.UnrolledSl2.ModifiedTrace
import Canon.Published3.ModifiedTrace.AmbidextrousTrace.Sanity

/-!
# Tests for the modified trace on projective weight modules

* The modified trace exists and is the only one with its properties.
* It is cyclic, agrees with partial traces, and every right trace on the projective modules is a
  multiple of it.  It is the trace that any of the ambidextrous modules `V_α` generates, with the
  factor `d(α)`.
* Its values on the identities of the modules `V_α` are the modified dimensions; for `r = 2` they
  are `-1` for `V_0` and `-√2` for `V_(1/2)`.  So it is not the quantum trace, which is zero there.
-/

namespace Published2.UnrolledSl2.ModifiedTraceSanity

open CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2 QuantumGroup.UnrolledSl2.WeightModuleB
open _root_.ModifiedTrace (IsAmbidextrous IsRightTrace rightIdealOf)
open Published3.ModifiedTrace (ambidextrousTrace eq_smul_ambidextrousTrace)

variable {r : ℕ} [NeZero r]

/-- Link. The modified trace is the one family of linear forms that is a modified trace. -/
theorem isModifiedTrace_iff
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ} :
    CGP.IsModifiedTrace r t ↔ t = modifiedTrace r := by
  have h := Classical.epsilon_spec (CGP.exists_isModifiedTrace r)
  exact ⟨fun ht => ht.eq h, fun ht => ht ▸ h⟩

/-- Value. On the identity of `V_α` it is the modified dimension. -/
theorem modifiedTrace_id {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    modifiedTrace r ⟨typicalModule r α, projective_typicalModule hα⟩ (𝟙 _) = CGP.modifiedDim r α :=
  (isModifiedTrace_iff.2 rfl).2 α _ hα

/-- Value. For `r = 2` the modified trace of the identity of `V_0` is `-1`. -/
theorem modifiedTrace_two (hP : isProjective (WeightModuleB 2) (typicalModule 2 0)) :
    modifiedTrace 2 ⟨typicalModule 2 0, hP⟩ (𝟙 _) = -1 := by
  refine (modifiedTrace_id (.inr ⟨0, by simp⟩)).trans ?_
  rw [CGP.modifiedDim_zero_right]
  norm_num

/-- Value. For `r = 2` the modified trace of the identity of `V_(1/2)` is `-√2`. -/
theorem modifiedTrace_two_half (hP : isProjective (WeightModuleB 2) (typicalModule 2 (1 / 2))) :
    modifiedTrace 2 ⟨typicalModule 2 (1 / 2), hP⟩ (𝟙 _) = -(Real.sqrt 2 : ℂ) := by
  refine (modifiedTrace_id (.inl fun n h => ?_)).trans CGP.modifiedDim_two_one_half
  have h1 : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

/-- Property. It is cyclic. -/
theorem modifiedTrace_comm (P Q : (isProjective (WeightModuleB r)).FullSubcategory)
    (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj) :
    modifiedTrace r P (f ≫ g) = modifiedTrace r Q (g ≫ f) :=
  (isModifiedTrace_iff.2 rfl).1.2.2.1 P Q f g

/-- Property. The modified trace on `P ⊗ W` is that on `P` of the partial trace over `W`. -/
theorem modifiedTrace_tensor (P : (isProjective (WeightModuleB r)).FullSubcategory)
    (W : WeightModuleB r) (h : isProjective (WeightModuleB r) (P.obj ⊗ W))
    (f : P.obj ⊗ W ⟶ P.obj ⊗ W) :
    modifiedTrace r ⟨P.obj ⊗ W, h⟩ f =
      modifiedTrace r P (ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W f) :=
  (isModifiedTrace_iff.2 rfl).1.2.2.2 P W h f

/-- A right trace on the projective modules is the trace that an ambidextrous module `V_α`
generates, multiplied by its value on the identity of `V_α`. -/
theorem eq_smul_of_isRightTrace {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (hJ : IsAmbidextrous ℂ (WeightModuleB.twist r) (typicalModule r α))
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t)
    (P : (isProjective (WeightModuleB r)).FullSubcategory) :
    t P = t ⟨typicalModule r α, projective_typicalModule hα⟩ (𝟙 _) •
      ambidextrousTrace hJ ⟨P.obj, isProjective_eq_rightIdealOf hα ▸ P.property⟩ := by
  have key : ∀ {I : ObjectProperty (WeightModuleB r)} (hI : I = rightIdealOf (typicalModule r α))
      {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
      (_ : IsRightTrace (WeightModuleB.twist r) I t) (hJI : I (typicalModule r α))
      (P : I.FullSubcategory),
      t P = t ⟨_, hJI⟩ (𝟙 _) • ambidextrousTrace hJ ⟨P.obj, hI ▸ P.property⟩ := by
    rintro I rfl t ht hJI P
    exact congrFun (eq_smul_ambidextrousTrace hJ ht) P
  exact key (isProjective_eq_rightIdealOf hα) ht _ P

/-- Property. Every ambidextrous module `V_α` generates the modified trace, with the factor
`d(α)`. -/
theorem modifiedTrace_eq_smul {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (hJ : IsAmbidextrous ℂ (WeightModuleB.twist r) (typicalModule r α))
    (P : (isProjective (WeightModuleB r)).FullSubcategory) :
    modifiedTrace r P = CGP.modifiedDim r α •
      ambidextrousTrace hJ ⟨P.obj, isProjective_eq_rightIdealOf hα ▸ P.property⟩ := by
  rw [eq_smul_of_isRightTrace hα hJ (isModifiedTrace_iff.2 rfl).1 P, modifiedTrace_id hα]

/-- Property. Every right trace on the projective modules is a multiple of the modified trace. -/
theorem exists_eq_smul_modifiedTrace
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t) :
    ∃ c : ℂ, t = c • modifiedTrace r := by
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  have hJ : IsAmbidextrous ℂ (twist r) (typicalModule r 0) :=
    isAmbidextrous_typicalModule _ (isRibbon_of_ribbonSum _ CGP.ribbonSum_twist) h0
  refine ⟨t ⟨_, projective_typicalModule h0⟩ (𝟙 _) / CGP.modifiedDim r 0, funext fun P => ?_⟩
  rw [eq_smul_of_isRightTrace h0 hJ ht P, Pi.smul_apply, modifiedTrace_eq_smul h0 hJ, smul_smul,
    div_mul_cancel₀ _ (CGP.modifiedDim_ne_zero (NeZero.ne r) h0)]

end Published2.UnrolledSl2.ModifiedTraceSanity
