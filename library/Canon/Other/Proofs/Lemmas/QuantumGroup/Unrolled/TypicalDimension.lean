import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletSkein
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DualPair
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalTrace

/-!
# The unit and the two-dimensional module outside the typical ideal

The weights of a typical module at the pivot cancel, so its quantum dimension is zero, while its
modified dimension is not. So the unit is not in the ideal of the typical modules, and for `r ≥ 3`,
where the circle of the two-dimensional module is not zero, nor is that module.

## Main results

* `Canon.UnrolledWeightModule.coevaluation_pivotalEvaluation_eq_zero`
* `Canon.UnrolledWeightModule.not_generated_unit`, `not_generated_doublet`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.UnrolledWeightModule

open ModifiedTraceConstruction UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The weights of a typical module at the pivot cancel. -/
theorem sum_qPow_pivot_eq_zero (α : ℂ) :
    ∑ j : Fin r, qPow r (-((r - 1 : ℕ) * hwWeight r α j)) = 0 := by
  have h1 : ∀ j : Fin r, qPow r (-((r - 1 : ℕ) * hwWeight r α j)) =
      qPow r (-((r - 1 : ℕ) * (α + r - 1))) * qPow r (2 * (r - 1 : ℕ)) ^ (j : ℕ) := fun j => by
    rw [← qPow_nat_mul, ← qPow_add, hwWeight]; congr 1; ring
  have hr : 2 ≤ r := Nat.AtLeastTwo.prop
  have hne : qPow r (2 * (r - 1 : ℕ)) ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 h
    have hn' : ((r - 1 : ℕ) : ℤ) = r * n := by
      have : ((r - 1 : ℕ) : ℂ) = ((r * n : ℤ) : ℂ) := by push_cast; linear_combination hn / 2
      exact_mod_cast this
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · nlinarith [Int.natCast_nonneg (r - 1), mul_neg_of_pos_of_neg (show (0 : ℤ) < r by omega) hlt]
    · omega
    · have : (r : ℤ) ≤ r * n := le_mul_of_one_le_right (by omega) hgt
      omega
  have hpow : qPow r (2 * (r - 1 : ℕ)) ^ r = 1 := by
    rw [← qPow_nat_mul]
    exact (qPow_eq_one_iff (NeZero.ne r)).2 ⟨(r - 1 : ℕ), by push_cast; ring⟩
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range fun i => qPow r (2 * (r - 1 : ℕ)) ^ i, geom_sum_eq hne, hpow]
  simp

/-- The quantum dimension of a typical module is zero. -/
theorem coevaluation_pivotalEvaluation_eq_zero (α : ℂ) :
    η_ (highestWeightModule r α) (highestWeightModule r α)ᘁ ≫
      pivotalEvaluation (highestWeightModule r α) = 0 := by
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring ?_)))
  show linearMap (pivotalEvaluation (highestWeightModule r α))
    (linearMap (η_ (highestWeightModule r α) (highestWeightModule r α)ᘁ) (1 : ℂ)) = (0 : ℂ)
  rw [coevaluation_highestWeightModule]
  refine (map_sum (linearMap (pivotalEvaluation (highestWeightModule r α))) _ _).trans
    ((Finset.sum_congr rfl fun j _ => ?_).trans (sum_qPow_pivot_eq_zero α))
  refine (pivotalEvaluation_tmul _ _ _).trans ?_
  refine (congrArg (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ)
    (action_Kinv_pow (highestWeightModule r α).property (single_mem_weightSpace α j) _)).trans ?_
  show qPow r _ * (Pi.single j 1 : Fin r → ℂ) j = _
  rw [Pi.single_eq_same, mul_one]

/-- The unit is not in the ideal of the typical modules. -/
theorem not_generated_unit :
    ¬ rightIdealGeneratedBy (idealGenerator r) (𝟙_ (UnrolledWeightModule r)) := fun h1 => by
  have ht := isModifiedTrace_typicalTrace (r := r)
  have hI := isObjectIdeal_rightIdealGeneratedBy (idealGenerator r)
  set J := idealGenerator r
  have hJ : rightIdealGeneratedBy J J := generated_highestWeightModule I_mem_typicalParameters
  have h := hI.tensor_left (𝟙_ _) hJ
  have e₁ : typicalTrace r _ hJ (𝟙 J) = typicalTrace r _ h (𝟙 _) := by
    rw [← (λ_ J).inv_hom_id, ht.cyclic hJ h (λ_ J).inv (λ_ J).hom, Iso.hom_inv_id]
  have e₂ : rightPartialTrace J (𝟙 (𝟙_ (UnrolledWeightModule r) ⊗ J)) = 0 := by
    simp only [rightPartialTrace, id_whiskerRight, Category.id_comp]
    rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      coevaluation_pivotalEvaluation_eq_zero]
    simp
  refine modifiedDim_ne_zero (I_mem_typicalParameters (r := r)) ?_
  rw [← typicalTrace_generator hJ, e₁, ht.right_partial h1 h, e₂, map_zero]

/-- For `r ≥ 3` the circle of the two-dimensional module is not zero. -/
theorem doublet_circle_ne_zero (hr : 3 ≤ r) :
    -(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2 ≠ 0 := fun h0 => by
  have hq : qPow r (1 / 2) ≠ 0 := qPow_ne_zero _ _
  have h4 : qPow r (1 / 2) ^ 4 = -1 := by
    field_simp at h0
    linear_combination -h0
  rw [← qPow_nat_mul, show ((4 : ℕ) : ℂ) * (1 / 2) = 2 by norm_num] at h4
  have h1 : qPow r (2 + (r : ℂ)) = 1 := by rw [qPow_add, h4, qPow_self]; norm_num
  obtain ⟨n, hn⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 h1
  have hn' : (2 : ℤ) + r = 2 * r * n := by exact_mod_cast hn
  rcases lt_trichotomy n 1 with hlt | rfl | hgt
  · nlinarith
  · omega
  · nlinarith

/-- For `r ≥ 3` the two-dimensional module is not in the ideal of the typical modules. -/
theorem not_generated_doublet (hr : 3 ≤ r) :
    ¬ rightIdealGeneratedBy (idealGenerator r) (doublet r) := fun h => by
  have hc := doublet_circle_ne_zero (r := r) hr
  refine not_generated_unit (r := r) ((isObjectIdeal_rightIdealGeneratedBy _).of_retract
    { i := doubletCup r
      r := (-(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2)⁻¹ • doubletCap r
      retract := ?_ } ((isObjectIdeal_rightIdealGeneratedBy _).tensor_right (doublet r) h))
  rw [Linear.comp_smul, doubletCup_doubletCap, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Canon.UnrolledWeightModule
