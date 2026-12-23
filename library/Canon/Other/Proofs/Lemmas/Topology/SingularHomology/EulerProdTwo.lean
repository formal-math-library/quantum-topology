import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# The Euler characteristic of a space times two contractible pieces

## Main results

* `Canon.HasEulerChar.prod_two`
-/

noncomputable section

open Set Topology

namespace Canon

/-- A space times two separated contractible pieces has twice its Euler characteristic. -/
theorem HasEulerChar.prod_two {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {c : ℤ}
    (hc : HasEulerChar X c) {D D₁ D₂ O₁ O₂ : Set Y} (hD : D = D₁ ∪ D₂) (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) (h₁ : D₁ ⊆ O₁) (h₂ : D₂ ⊆ O₂) (hO : Disjoint O₁ O₂)
    [ContractibleSpace D₁] [ContractibleSpace D₂] : HasEulerChar (X × D) (2 * c) := by
  subst hD
  rw [two_mul]
  have hpc : ∀ {O : Set Y}, IsOpen O → IsOpen {p : X × ↥(D₁ ∪ D₂) | (p.2 : Y) ∈ O} := fun h =>
    h.preimage (continuous_subtype_val.comp continuous_snd)
  refine HasEulerChar.of_disjoint (hpc hO₁) (hpc hO₂)
    (eq_univ_of_forall fun p => p.2.2.imp (fun h => h₁ h) fun h => h₂ h)
    (disjoint_left.2 fun p hp hq => disjoint_left.1 hO hp hq)
    ((hc.prod_contractible (Y := D₁)).of_homeomorph ?_)
    ((hc.prod_contractible (Y := D₂)).of_homeomorph ?_)
  · exact {
      toFun := fun p => ⟨(p.1, ⟨p.2, Or.inl p.2.2⟩), h₁ p.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.1.2.2.resolve_right fun h =>
        disjoint_left.1 hO p.2 (h₂ h)⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · exact {
      toFun := fun p => ⟨(p.1, ⟨p.2, Or.inr p.2.2⟩), h₂ p.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.1.2.2.resolve_left fun h =>
        disjoint_left.1 hO (h₁ h) p.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end Canon
