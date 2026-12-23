import Canon.Other.Proofs.Lemmas.Category.Fusion.IsotypicFusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules

/-!
# Modules of a degree outside the integers

Between simple projective modules of different parameters there is no morphism but zero, and a
module of a degree outside the integers is the sum of such modules.

## Main results

* `Canon.UnrolledWeightModule.hom_eq_zero_of_ne`, `Canon.UnrolledWeightModule.exists_retracts`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Finset

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- Typical modules of different parameters have no morphism between them but zero. -/
lemma hom_eq_zero_of_ne {a b : ℂ} (ha : ∀ n : ℤ, a ≠ n) (hab : a ≠ b)
    (f : highestWeightModule r a ⟶ highestWeightModule r b) : f = 0 := by
  by_contra hf
  have hinj := injective_of_ne_zero (.inl ha) hf
  have := isIso_of_bijective ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (linearMap f : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)))).1 hinj⟩
  exact hab (eq_of_highestWeightModule_iso (asIso f))

/-- A module of a degree outside the integers is a sum of typical modules of that degree. -/
lemma exists_retracts {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : ∀ n : ℤ, g ≠ QuotientAddGroup.mk (n : ℂ)) {A : UnrolledWeightModule r}
    (hA : weightDegree (r := r) g A) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (π : ∀ i, A ⟶ highestWeightModule r (a i))
      (ι : ∀ i, highestWeightModule r (a i) ⟶ A),
      (∀ i, (∀ k : ℤ, a i ≠ k) ∧ QuotientAddGroup.mk (hwWeight r (a i) (0 : ℕ)) = g ∧
        ι i ≫ π i = 𝟙 _) ∧ ∑ i, π i ≫ ι i = 𝟙 A := by
  obtain ⟨n, a, ha, B, ⟨hB⟩, ⟨e⟩⟩ := exists_decomposition_highestWeightModule
    (noIntegralWeight_of_weightDegree (fun ⟨n, hn⟩ => hg n hn.symm) hA)
  refine ⟨n, a, fun i => e.hom ≫ B.π i, fun i => B.ι i ≫ e.inv, fun i => ⟨(ha i).1, ?_, by simp⟩,
    ?_⟩
  · exact hA _ ((ha i).2 _ ((Submodule.ne_bot_iff _).2 ⟨_,
      single_mem_weightSpace (a i) ⟨0, NeZero.pos r⟩, fun h => one_ne_zero (α := ℂ)
        ((Pi.single_eq_same (M := fun _ : Fin r => ℂ) _ 1).symm.trans
          (congrFun h ⟨0, NeZero.pos r⟩))⟩))
  · have : (fun i => (e.hom ≫ B.π i) ≫ B.ι i ≫ e.inv) =
        fun i => e.hom ≫ (B.π i ≫ B.ι i) ≫ e.inv := by
      funext i; simp
    rw [this, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hB,
      Category.id_comp, e.hom_inv_id]

end Canon.UnrolledWeightModule
