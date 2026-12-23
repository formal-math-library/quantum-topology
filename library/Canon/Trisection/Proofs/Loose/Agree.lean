/-
Two loose systems that agree wherever they meet other colours.
-/
import Canon.Trisection.Proofs.Loose.Basic

/-!
# Changes away from the other colours

A curve changed only where it meets no curve of another colour keeps every marking.

## Main results

* `HandleCalculus.IsMarkingOf.of_agree_off`.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {col : I → Fin 3} {γ γ' : I → SimpleClosedCurve (𝓡 2) F} {X : Type}
  {o : ManifoldOrientation (𝓡 2) F} {M : Marking col X} {pt : X → F} {i : I}

/-- If only the curve `i` changes, and it changes at no point of a curve of another colour, then
the marking stays one. -/
theorem IsMarkingOf.of_agree_off (h : IsMarkingOf o γ M pt) (heq : ∀ j, j ≠ i → γ' j = γ j)
    (hev : ∀ t j, col j ≠ col i → (γ i t ∈ (γ j).range ∨ γ' i t ∈ (γ j).range) →
      (γ' i).toFun =ᶠ[𝓝 t] (γ i).toFun) :
    IsMarkingOf o γ' M pt := by
  have hne : ∀ {j}, col j ≠ col i → γ' j = γ j := fun hj => heq _ fun he => hj (congrArg col he)
  have hmove : ∀ z j, col j ≠ col i → z ∈ (γ j).range →
      (z ∈ (γ' i).range ↔ z ∈ (γ i).range) := by
    intro z j hj hz
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hev t j hj (.inr hz)).self_of_nhds.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hev t j hj (.inl hz)).self_of_nhds⟩
  have hkeep : ∀ x k, M.On x k →
      γ' k (M.pos x k) = γ k (M.pos x k) ∧
        (γ' k).velocity (M.pos x k) = (γ k).velocity (M.pos x k) := by
    intro x k hk
    by_cases hki : k = i
    swap
    · rw [heq k hki]
      exact ⟨rfl, rfl⟩
    subst hki
    obtain ⟨c, hcm, hck⟩ : ∃ c, c ≠ M.miss x ∧ c ≠ col k :=
      (show ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b by decide) _ _
    have he := hev (M.pos x k) (M.curve x c) (by rw [M.col_curve x c hcm]; exact hck) (.inl (by
      rw [h.apply_pos x k hk]
      exact ⟨_, h.apply_time hcm⟩))
    exact ⟨he.self_of_nhds,
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) he.mfderiv_eq⟩
  refine ⟨h.injective, fun x k hk => by rw [(hkeep x k hk).1, h.apply_pos x k hk],
    fun x k hk => ?_, fun a b z hab ha hb => ?_, h.windowed, fun x => ?_⟩
  · by_cases hki : k = i
    swap
    · exact h.on_of_mem x k (heq k hki ▸ hk)
    subst hki
    obtain ⟨c, hcm, hck⟩ : ∃ c, c ≠ M.miss x ∧ c ≠ col k :=
      (show ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b by decide) _ _
    exact h.on_of_mem x k ((hmove _ _ (by rw [M.col_curve x c hcm]; exact hck)
      ⟨_, h.apply_time hcm⟩).1 hk)
  · by_cases hai : a = i <;> by_cases hbi : b = i
    · exact absurd (by rw [hai, hbi]) hab
    · subst hai
      rw [heq b hbi] at hb
      exact h.exists_crossing a b z hab ((hmove z b (Ne.symm hab) hb).1 ha) hb
    · subst hbi
      rw [heq a hai] at ha
      exact h.exists_crossing a b z hab ha ((hmove z a hab ha).1 hb)
    · rw [heq a hai] at ha
      rw [heq b hbi] at hb
      exact h.exists_crossing a b z hab ha hb
  · obtain ⟨ne1, ne2, -⟩ := add_one_ne (M.miss x)
    rw [h.sign_iff, ← Marking.pos_curve ne1, ← Marking.pos_curve ne2,
      (hkeep x _ (Marking.on_curve ne1)).2, (hkeep x _ (Marking.on_curve ne2)).2]

end HandleCalculus

end
