import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading

/-!
# The degree of a module of highest weight

The module of highest weight `α + r - 1` has that degree modulo two and no other. A module with
two degrees is zero.

## Main results

* `Canon.UnrolledWeightModule.weightDegree_highestWeightModule_iff`.
* `Canon.UnrolledWeightModule.id_eq_zero_of_weightDegree`.
-/

noncomputable section

namespace Canon.UnrolledWeightModule

open CategoryTheory UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- A module with two degrees is zero. -/
theorem id_eq_zero_of_weightDegree {A : UnrolledWeightModule r}
    {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hg : weightDegree g A) (hg' : weightDegree g' A)
    (hne : g ≠ g') : 𝟙 A = 0 := by
  have hbot : ∀ μ, weightSpace (toModule A) μ = ⊥ := fun μ => by
    by_contra h
    exact hne ((hg μ h).symm.trans (hg' μ h))
  have htop := A.property.1
  simp only [show ∀ μ, weightSpace A.obj μ = ⊥ from hbot, iSup_bot] at htop
  have : Subsingleton A.obj := (Submodule.subsingleton_iff ℂ).1 (subsingleton_of_bot_eq_top htop)
  ext x
  exact Subsingleton.elim _ _

/-- The degree of `V_α` is `α + r - 1` modulo two, and it has no other. -/
theorem weightDegree_highestWeightModule_iff {α : ℂ} {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    weightDegree (r := r) g (highestWeightModule r α) ↔
      g = QuotientAddGroup.mk (α + r - 1) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h0 : hwWeight r α 0 = α + r - 1 := by simp [hwWeight]
  constructor
  · intro h
    refine Eq.trans (h (hwWeight r α (⟨0, hr⟩ : Fin r))
      ((Submodule.ne_bot_iff _).2 ⟨_, single_mem_weightSpace α ⟨0, hr⟩, fun e ↦ ?_⟩)).symm ?_
    · have := congrFun (e : (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) = (0 : Fin r → ℂ)) ⟨0, hr⟩
      rw [Pi.single_eq_same] at this
      exact one_ne_zero this
    · exact congrArg _ h0
  · rintro rfl
    exact weightDegree_highestWeightModule (congrArg _ h0)

end Canon.UnrolledWeightModule

end
