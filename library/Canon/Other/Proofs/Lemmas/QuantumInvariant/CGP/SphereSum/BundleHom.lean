import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Algebra

/-!
# Morphisms of a pair of strands across a sphere

The content of a ball behind a sphere is a morphism out of the ends across the sphere into the
unit. Out of or into the ends `V_a` downward and upward it is a multiple of the arc.

## Main results

* `Canon.UnrolledWeightModule.exists_eq_smul_eval_cap_flip`, `exists_eq_smul_eval_cup_flip`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {a c : ℂ}

/-- The ends `V_a` downward and upward are `V_a ⊗ V_a*`, through the braiding. -/
private def flipPairEndsIso (a : ℂ) :
    endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ≅
      dualPair r a a :=
  whiskerLeftIso _ (ρ_ _) ≪≫ (β_ (highestWeightModule r a) _).symm

/-- A morphism from `V_a` downward and upward to the unit is a multiple of the arc. -/
theorem exists_eq_smul_eval_cap_flip
    (f : endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))) :
    ∃ z : ℂ, f = z • (ofGenerator (.cap (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        [(highestWeightModule r a, false), (highestWeightModule r a, true)] []).eval id
          (fun _ _ g => g) := by
  let V := highestWeightModule r a
  obtain ⟨z, hz⟩ := exists_eq_smul_pivotalEvaluation ((flipPairEndsIso a).inv ≫ f)
  obtain ⟨c, hc : c • 𝟙 V = (RibbonCategory.twist V).hom⟩ :=
    (hasScalarEnd_highestWeightModule (r := r) a).bijective_smul_id.2 (RibbonCategory.twist V).hom
  refine ⟨z * c, (cancel_epi (flipPairEndsIso a).inv).1 (hz.trans ?_)⟩
  refine Eq.trans ?_ (congrArg (fun m => (flipPairEndsIso a).inv ≫ ((z * c) • m))
    (eval_ofGenerator id (fun _ _ g => g) (.cap (V, false))).symm)
  refine Eq.trans ?_ (Linear.comp_smul _ _ _ (flipPairEndsIso a).inv (z * c) _).symm
  show z • pivotalEvaluation V = (z * c) • (((β_ V Vᘁ).hom ≫
    (Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).inv) ≫
      (Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).hom ≫ ε_ V Vᘁ)
  rw [pivotalEvaluation_eq_leftEvaluation, RibbonCategory.leftEvaluation, ← hc,
    MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  simp only [Linear.smul_comp, Category.id_comp, smul_smul]

/-- A morphism from the unit to `V_a` downward and upward is a multiple of the arc. -/
theorem exists_eq_smul_eval_cup_flip
    (f : endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))) ⟶
      endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)]) :
    ∃ z : ℂ, f = z • (ofGenerator (.cup (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        [] [(highestWeightModule r a, false), (highestWeightModule r a, true)]).eval id
          (fun _ _ g => g) := by
  let V := highestWeightModule r a
  have hV := hasScalarEnd_highestWeightModule (r := r) a
  obtain ⟨z, hz⟩ := exists_eq_smul_coevaluation (f ≫ (flipPairEndsIso a).hom)
  obtain ⟨c, hc : c • 𝟙 V = (RibbonCategory.twist V).hom⟩ :=
    hV.bijective_smul_id.2 (RibbonCategory.twist V).hom
  have hc0 : c ≠ 0 := fun h => zero_ne_one (hV.bijective_smul_id.1
    (show (0 : ℂ) • 𝟙 V = (1 : ℂ) • 𝟙 V by
      rw [one_smul, zero_smul, ← (RibbonCategory.twist V).hom_inv_id, ← hc, h, zero_smul,
        Limits.zero_comp]))
  refine ⟨z / c, (cancel_mono (flipPairEndsIso a).hom).1 (hz.trans ?_)⟩
  refine Eq.trans ?_ (congrArg (fun m => ((z / c) • m) ≫ (flipPairEndsIso a).hom)
    (eval_ofGenerator id (fun _ _ g => g) (.cup (V, false))).symm)
  refine Eq.trans ?_ (Linear.smul_comp _ _ _ (z / c) _ (flipPairEndsIso a).hom).symm
  show z • η_ V Vᘁ = (z / c) • ((RibbonCategory.leftCoevaluation V ≫
    (Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).inv) ≫
      (Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).hom ≫ (β_ V Vᘁ).inv)
  rw [RibbonCategory.leftCoevaluation, ← hc, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Category.assoc, whiskerLeft_inv_hom_assoc]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.assoc,
    Iso.hom_inv_id, smul_smul, div_mul_cancel₀ _ hc0]

end Canon.UnrolledWeightModule

end
