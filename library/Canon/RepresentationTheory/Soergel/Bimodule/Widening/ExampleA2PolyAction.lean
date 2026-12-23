import Canon.RepresentationTheory.Soergel.Bimodule.Sanity

namespace CoxeterMatrix.Realization

open Module

/-- In `A₂` (`s = 0`, `t = 1`): a realization on `ℚ²` with coroots `α_r^∨ = e_r` and
`⟨α_r^∨, α_u⟩ = 2` for `r = u`, `-1` otherwise, exists; every such realization is faithful, and
`x = st` acts on `R = Sym(𝔥^*)` by `x(α_s) = α_t`, whereas `x⁻¹(α_s) = -(α_s + α_t)`; so
`g = α_s` separates the twist by `x` from the twist by `x⁻¹`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem polyAction_A2_rotation {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W) :
    (∃ P : (CoxeterMatrix.A 2).Realization ℚ (Fin 2 →₀ ℚ),
      (∀ r : Fin 2, P.coroot r = Finsupp.single r 1) ∧
        ∀ r u : Fin 2, P.root u (Finsupp.single r 1) = if r = u then 2 else -1) ∧
    ∀ P : (CoxeterMatrix.A 2).Realization ℚ (Fin 2 →₀ ℚ),
      (∀ r : Fin 2, P.coroot r = Finsupp.single r 1) →
      (∀ r u : Fin 2, P.root u (Finsupp.single r 1) = if r = u then 2 else -1) →
      P.IsFaithful cs ∧
        P.polyAction cs (cs.simple 0 * cs.simple 1) (SymmetricAlgebra.ι ℚ _ (P.root 0)) =
          SymmetricAlgebra.ι ℚ _ (P.root 1) ∧
        P.polyAction cs (cs.simple 0 * cs.simple 1)⁻¹ (SymmetricAlgebra.ι ℚ _ (P.root 0)) =
          -(SymmetricAlgebra.ι ℚ _ (P.root 0) + SymmetricAlgebra.ι ℚ _ (P.root 1)) ∧
        P.polyAction cs (cs.simple 0 * cs.simple 1) (SymmetricAlgebra.ι ℚ _ (P.root 0)) ≠
          P.polyAction cs (cs.simple 0 * cs.simple 1)⁻¹ (SymmetricAlgebra.ι ℚ _ (P.root 0)) := by
  refine ⟨⟨PrepA2.realA2, fun _ ↦ rfl, PrepA2.rootA2_single⟩, fun P hco hr ↦ ?_⟩
  have hv : ∀ (w : W) (φ : Dual ℚ (Fin 2 →₀ ℚ)), P.polyAction cs w (SymmetricAlgebra.ι ℚ _ φ) =
      SymmetricAlgebra.ι ℚ _ ((P.representation cs w⁻¹).dualMap φ) := fun w φ ↦ by
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  have hs : ∀ r : Fin 2, P.representation cs (cs.simple r) =
      preReflection (Finsupp.single r 1) (P.root r) := fun r ↦ by
    rw [representation_simple, hco]
  have hr' : ∀ (r u : Fin 2) (c : ℚ), P.root u (Finsupp.single r c) =
      c * (if r = u then 2 else -1) := fun r u c ↦ by
    rw [← Finsupp.smul_single_one, map_smul, hr, smul_eq_mul]
  have h1 : P.polyAction cs (cs.simple 0 * cs.simple 1) (SymmetricAlgebra.ι ℚ _ (P.root 0)) =
      SymmetricAlgebra.ι ℚ _ (P.root 1) := by
    rw [hv, mul_inv_rev, CoxeterSystem.inv_simple, CoxeterSystem.inv_simple, map_mul, hs, hs]
    congr 1
    ext a
    fin_cases a <;>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.dualMap_apply,
        Module.End.mul_apply, preReflection_apply, map_sub, smul_eq_mul, hr',
        Finsupp.smul_single] <;> norm_num
  have h2' : P.polyAction cs (cs.simple 0 * cs.simple 1)⁻¹ (SymmetricAlgebra.ι ℚ _ (P.root 0)) =
      SymmetricAlgebra.ι ℚ _ (-(P.root 0 + P.root 1)) := by
    rw [hv, inv_inv, map_mul, hs, hs]
    congr 1
    ext a
    fin_cases a <;>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.dualMap_apply,
        Module.End.mul_apply, preReflection_apply, map_sub, smul_eq_mul, hr',
        Finsupp.smul_single, LinearMap.neg_apply, LinearMap.add_apply] <;>
      norm_num
  have h2 : P.polyAction cs (cs.simple 0 * cs.simple 1)⁻¹ (SymmetricAlgebra.ι ℚ _ (P.root 0)) =
      -(SymmetricAlgebra.ι ℚ _ (P.root 0) + SymmetricAlgebra.ι ℚ _ (P.root 1)) := by
    rw [h2', map_neg, map_add]
  have hbab : cs.simple 1 * (cs.simple 0 * cs.simple 1) =
      cs.simple 0 * (cs.simple 1 * cs.simple 0) := by
    have h3 := cs.simple_mul_simple_pow 0 1
    rw [PrepA2.A2_apply_of_ne zero_ne_one, pow_succ, pow_succ, pow_one] at h3
    have h3' : cs.simple 0 * cs.simple 1 * cs.simple 0 *
        (cs.simple 1 * cs.simple 0 * cs.simple 1) = 1 := by
      simpa only [mul_assoc] using h3
    have h4 := eq_inv_of_mul_eq_one_left h3'
    simp only [mul_inv_rev, CoxeterSystem.inv_simple] at h4
    simpa only [mul_assoc] using h4.symm
  have hsix : ∀ w : W, w = 1 ∨ w = cs.simple 0 ∨ w = cs.simple 1 ∨
      w = cs.simple 0 * cs.simple 1 ∨ w = cs.simple 1 * cs.simple 0 ∨
      w = cs.simple 0 * cs.simple 1 * cs.simple 0 := fun w ↦ by
    induction w using cs.simple_induction_right with
    | one => exact Or.inl rfl
    | mul_simple_right w i hw =>
    fin_cases i <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mul_assoc, one_mul, cs.simple_mul_simple_self, cs.simple_mul_simple_cancel_left,
        mul_one, hbab, true_or, or_true, Fin.zero_eta, Fin.mk_one]
  have hfaith : P.IsFaithful cs := by
    rw [IsFaithful, injective_iff_map_eq_one]
    intro w hw
    have e0 := congrArg (fun f ↦ f (Finsupp.single (0 : Fin 2) (1 : ℚ)) 0) hw
    have e1 := congrArg (fun f ↦ f (Finsupp.single (1 : Fin 2) (1 : ℚ)) 1) hw
    rcases hsix w with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals
      exfalso
      simp [map_mul, hs, preReflection_apply, hr'] at e0 e1
      try norm_num at e0
      try norm_num at e1
  refine ⟨hfaith, h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have := congrArg (SymmetricAlgebra.lift
    (LinearMap.applyₗ (Finsupp.single (1 : Fin 2) (1 : ℚ)) : Dual ℚ (Fin 2 →₀ ℚ) →ₗ[ℚ] ℚ)) heq
  simp [SymmetricAlgebra.lift_ι_apply, hr] at this
  norm_num at this

end CoxeterMatrix.Realization
