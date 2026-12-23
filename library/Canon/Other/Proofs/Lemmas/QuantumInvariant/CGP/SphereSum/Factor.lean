import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Algebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveInjective

/-!
# A bundle factors through the bundles of the grading spheres

A bundle `X ⊗ Y` of two opposite degrees, one of them no integer, carries a morphism that is a sum
of composites through bundles `σ^n ⊗ (V₀ ⊗ V₀*)` and acts as the identity before every
morphism to the unit and after the circles with a Kirby colour round the bundle. Across a sphere
crossed by the bundle the identity can therefore be replaced by this morphism.

## Main results

* `Canon.UnrolledWeightModule.exists_factor_periodicity_dualPair`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

omit [r.AtLeastTwo] in
/-- The parameter zero is typical. -/
lemma zero_mem_typicalParameters : (0 : ℂ) ∈ typicalParameters r :=
  Or.inr ⟨0, by simp⟩

/-- A sum of circles round a bundle passes through every morphism out of it. -/
lemma sum_smul_encircle_comp {X Y : UnrolledWeightModule r} (f : X ⟶ Y)
    (Ω : UnrolledWeightModule r →₀ ℂ) :
    (Ω.sum fun U z => z • encircle U X) ≫ f = f ≫ Ω.sum fun U z => z • encircle U Y := by
  simp only [Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]
  exact Finset.sum_congr rfl fun U _ => congrArg _ (encircle_natural U f).symm

/-- For typical parameters a morphism carries the pivotal evaluation of `V_b` back to that of
`V_a`. -/
lemma exists_pivotalEvaluation_extension {a : ℂ} (ha : a ∈ typicalParameters r) (b : ℂ) :
    ∃ h : dualPair r a a ⟶ dualPair r b b,
      h ≫ pivotalEvaluation (highestWeightModule r b) =
        pivotalEvaluation (highestWeightModule r a) := by
  have : Nontrivial (highestWeightModule r b).obj := inferInstanceAs (Nontrivial (Fin r → ℂ))
  have := epi_of_surjective (surjective_pivotalEvaluation (V := highestWeightModule r b))
  have := projective_of_iso_typical ha (Iso.refl (highestWeightModule r a))
  have := projective_tensor (highestWeightModule r a)
    ((highestWeightModule r a)ᘁ : UnrolledWeightModule r)
  exact ⟨Projective.factorThru _ _, Projective.factorThru_comp _ _⟩

/-- A bundle of two strands `V_a`, `V_b*` with non-integral parameters an even integer apart
carries a morphism through the bundles of grading spheres that acts as the identity before every
morphism to the unit and after the circles. -/
private lemma exists_factor_pair {a b : ℂ} (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) {m : ℤ}
    (hab : b - a = 2 * m) :
    ∃ (n : ℤ) (p : dualPair r a b ⟶ (periodicity r).obj ⟨n⟩ ⊗ dualPair r 0 0)
      (q : (periodicity r).obj ⟨n⟩ ⊗ dualPair r 0 0 ⟶ dualPair r a b),
      (∀ x : dualPair r a b ⟶ 𝟙_ (UnrolledWeightModule r), p ≫ q ≫ x = x) ∧
        ∀ α : ℂ, (∀ k : ℤ, α ≠ k) →
          ((kirbyColour r α).sum fun U z => z • encircle U (dualPair r a b)) ≫ p ≫ q =
            (kirbyColour r α).sum fun U z => z • encircle U (dualPair r a b) := by
  by_cases hm : (halfOrder r : ℤ) ∣ m
  · obtain ⟨j, hj⟩ := hm
    obtain ⟨e⟩ := nonempty_rightDual_periodicity_iso (r := r) ha (-j)
    have hb' : b = a - 2 * halfOrder r * ((-j : ℤ) : ℂ) := by
      have : (m : ℂ) = (halfOrder r : ℂ) * j := by exact_mod_cast hj
      push_cast
      linear_combination hab + 2 * this
    subst hb'
    let E : dualPair r a (a - 2 * halfOrder r * ((-j : ℤ) : ℂ)) ≅
        (periodicity r).obj ⟨-j⟩ ⊗ dualPair r a a :=
      whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _
    have hat : a ∈ typicalParameters r := Or.inl ha
    obtain ⟨h, hh⟩ := exists_pivotalEvaluation_extension (r := r) hat 0
    obtain ⟨h', hh'⟩ :=
      exists_pivotalEvaluation_extension (r := r) zero_mem_typicalParameters a
    have hfix : (h ≫ h') ≫ pivotalEvaluation (highestWeightModule r a) =
        pivotalEvaluation (highestWeightModule r a) := by
      rw [Category.assoc, hh', hh]
    refine ⟨-j, E.hom ≫ _ ◁ h, _ ◁ h' ≫ E.inv, fun x => ?_, fun α hα => ?_⟩
    · rw [← cancel_epi E.inv]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      exact periodicity_whiskerLeft_comp_eq_self hat hfix (E.inv ≫ x)
    · rw [sum_smul_encircle_comp, ← cancel_epi E.inv, ← cancel_mono E.hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [sum_smul_encircle_comp E.hom, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp only [Linear.comp_smul, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hfix,
        sum_encircle_periodicity_dualPair hat hα]
  · obtain ⟨e⟩ := periodicity_obj_zero (r := r)
    let E : (periodicity r).obj ⟨0⟩ ⊗ dualPair r a b ≅ dualPair r a b :=
      whiskerRightIso e _ ≪≫ λ_ _
    have hne : b ≠ a + 2 * halfOrder r * ((0 : ℤ) : ℂ) := fun h => hm (by
      have : ((2 * m : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by push_cast at h ⊢; linear_combination h - hab
      have h2 : 2 * m = 0 := by exact_mod_cast this
      rw [show m = 0 by omega]
      exact dvd_zero _)
    refine ⟨0, 0, 0, fun x => ?_, fun α hα => ?_⟩
    · rw [Limits.zero_comp]
      refine (cancel_epi E.hom).1 ?_
      rw [Limits.comp_zero, hom_periodicity_dualPair_unit_eq_zero (Or.inl hb) hne (E.hom ≫ x)]
    · have hz : ((kirbyColour r α).sum fun U z => z • encircle U (dualPair r a b)) = 0 := by
        rw [← cancel_epi E.hom, ← sum_smul_encircle_comp,
          sum_encircle_periodicity_dualPair_eq_zero (Or.inl hb) hα (m := -m)
            (by push_cast; linear_combination -hab) (by simpa using hm) 0,
          Limits.zero_comp, Limits.comp_zero]
      rw [hz, Limits.zero_comp]

/-- A bundle `X ⊗ Y` of two opposite degrees, one of them no integer, carries a sum of composites
through the bundles of grading spheres that acts as the identity before the unit and after the
circles with a Kirby colour. -/
theorem exists_factor_periodicity_dualPair {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : ∀ n : ℤ, g ≠ QuotientAddGroup.mk (n : ℂ)) {X Y W : UnrolledWeightModule r}
    (hX : weightDegree (r := r) g X) (hY : weightDegree (r := r) (-g) Y) (e : W ≅ X ⊗ Y) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
      (p : ∀ i, W ⟶ (periodicity r).obj ⟨n i⟩ ⊗ dualPair r 0 0)
      (q : ∀ i, (periodicity r).obj ⟨n i⟩ ⊗ dualPair r 0 0 ⟶ W),
      (∀ x : W ⟶ 𝟙_ (UnrolledWeightModule r), (∑ i, p i ≫ q i) ≫ x = x) ∧
        ∀ α : ℂ, (∀ k : ℤ, α ≠ k) →
          ((kirbyColour r α).sum fun U z => z • encircle U W) ≫ ∑ i, p i ≫ q i =
            (kirbyColour r α).sum fun U z => z • encircle U W := by
  obtain ⟨N, a, π, ι, ha, htot⟩ := exists_retracts hg hX
  choose M b π' ι' hb htot' using fun i : Fin N =>
    exists_decomposition_rightDual_of_weightDegree (a := a i) (ha i).1
      (X := Y) ((ha i).2.1 ▸ hY)
  choose m hm using fun k : Σ i, Fin (M i) => (hb k.1 k.2).2.1
  choose n p q hp hq using fun k : Σ i, Fin (M i) =>
    exists_factor_pair (r := r) (ha k.1).1 (hb k.1 k.2).1 (hm k)
  let P (k : Σ i, Fin (M i)) : W ⟶ dualPair r (a k.1) (b k.1 k.2) :=
    e.hom ≫ (π k.1 ⊗ₘ π' k.1 k.2)
  let Q (k : Σ i, Fin (M i)) : dualPair r (a k.1) (b k.1 k.2) ⟶ W :=
    (ι k.1 ⊗ₘ ι' k.1 k.2) ≫ e.inv
  have hid : ∑ k, P k ≫ Q k = 𝟙 W := by
    have : ∀ k, P k ≫ Q k = e.hom ≫ ((π k.1 ≫ ι k.1) ⊗ₘ (π' k.1 k.2 ≫ ι' k.1 k.2)) ≫ e.inv :=
      fun k => by
      simp only [P, Q, Category.assoc]
      rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp_rw [this]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, Fintype.sum_sigma]
    simp only [tensorHom_def, ← Preadditive.comp_sum, ← whiskerLeft_sum, htot',
      MonoidalCategory.whiskerLeft_id, Category.comp_id, ← sum_whiskerRight, htot,
      MonoidalCategory.id_whiskerRight, Category.id_comp, e.hom_inv_id]
  refine ⟨Σ i, Fin (M i), inferInstance, n, fun k => P k ≫ p k, fun k => q k ≫ Q k,
    fun x => ?_, fun α hα => ?_⟩
  · conv_rhs => rw [← Category.id_comp x, ← hid]
    simp only [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [Category.assoc] using congrArg (P k ≫ ·) (hp k (Q k ≫ x))
  · conv_rhs => rw [← Category.comp_id ((kirbyColour r α).sum fun U z => z • encircle U W), ← hid]
    simp only [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := congrArg (fun f => P k ≫ f ≫ Q k) (hq k α hα)
    simp only [Category.assoc] at h1 ⊢
    rw [reassoc_of% (sum_smul_encircle_comp (P k) (kirbyColour r α)),
      reassoc_of% (sum_smul_encircle_comp (P k) (kirbyColour r α))]
    exact h1

end Canon.UnrolledWeightModule

end
