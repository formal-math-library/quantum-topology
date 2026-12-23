import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Algebra
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Fusion
import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue

/-!
# The fusion scalar and the constants of the closed values

The parameter of the relative modularity is `r' r²`. So the scalar of the fusion rule at a
typical `V_a` is inverse to `η λ d(a)`. The rule holds as well with the downward strand first.

## Main results

* `Canon.UnrolledWeightModule.modularityParameter_eq`
* `Canon.UnrolledWeightModule.cgpEta_mul_cgpLambda_mul_pairFusionScalar`
* `Canon.UnrolledWeightModule.eval_cap_comp_cup_flip`,
  `sum_kirbyColour_eval_encircling_pair_flip`
* `Canon.UnrolledWeightModule.eq_mul_of_encircled_pair`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {a : ℂ}

/-- The parameter of the relative modularity is `r' r²`. -/
theorem modularityParameter_eq : modularityParameter r = halfOrder r * (r : ℂ) ^ 2 := by
  have h2 : 2 ≤ r := Nat.AtLeastTwo.prop
  set p : ℂ := ∏ j ∈ range (r - 1), qBracket r (j + 1 : ℕ)
  set B : ℂ := qBracket r 1
  have hB : B ≠ 0 := qBracket_one_ne_zero
  have hp : p ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
    qBracket_natCast_ne_zero j.succ_pos (by have := mem_range.1 hj; omega)
  have hprod : ∏ t ∈ range (r - 1), (qBracket r (t + 1 : ℕ) / B) ^ 2 =
      p ^ 2 / B ^ (2 * (r - 1)) := by
    rw [prod_pow, prod_div_distrib, prod_const, card_range, div_pow, ← pow_mul,
      mul_comm (r - 1) 2]
  have hq : qPow r (((r - 1 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) - 1) / 2) ^ 2 *
      qPow r (-(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) = (-1) ^ (r - 1) := by
    rw [← qPow_nat_mul, ← qPow_add]
    have e : (((2 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) - 1) / 2) +
        -(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) = -(((r - 1 : ℕ) : ℂ) * r) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      push_cast
      ring
    rw [e, qPow_neg, qPow_nat_mul, qPow_self, ← inv_pow]
    norm_num
  have hs : ((-1 : ℂ) ^ (r - 1)) * (-1) ^ (r - 1) = 1 := by rw [← mul_pow]; norm_num
  rw [modularityParameter, kirbyConst, rMatrixCoeff, hprod]
  change (halfOrder r : ℂ) * (r : ℂ) ^ 2 *
    (B ^ (2 * (r - 1)) / p * qPow r (((r - 1 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) - 1) / 2)) ^ 2 *
      qPow r (-(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) / B ^ (2 * (r - 1)) *
      ((-1) ^ (r - 1) * (p ^ 2 / B ^ (2 * (r - 1)))) = _
  have hBn : B ^ (2 * (r - 1)) ≠ 0 := pow_ne_zero _ hB
  generalize qPow r (-(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) = c at hq ⊢
  field_simp
  linear_combination ((halfOrder r : ℂ) * (r : ℂ) ^ 2 * (-1) ^ (r - 1)) * hq +
    ((halfOrder r : ℂ) * (r : ℂ) ^ 2) * hs

/-- The fusion scalar at a typical `V_a` is inverse to `η λ d(a)`. -/
theorem cgpEta_mul_cgpLambda_mul_pairFusionScalar (ha : a ∈ typicalParameters r) :
    cgpEta r * cgpLambda r * modifiedDim r a * pairFusionScalar r a = 1 := by
  have hh : (halfOrder r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 halfOrder_pos.ne'
  have hs : (Real.sqrt (halfOrder r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast halfOrder_pos))
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hd := modifiedDim_ne_zero ha
  have hdiv : halfOrder r ∣ r := by
    rw [halfOrder]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      exact ⟨2, by omega⟩
    · exact dvd_rfl
  rw [pairFusionScalar, modularityParameter_eq, cgpEta, cgpLambda,
    Nat.cast_div hdiv hh]
  field_simp

/-- A maximum followed by a minimum with the downward strand first is the conjugate by the
braiding of the evaluation followed by the coevaluation. -/
theorem eval_cap_comp_cup_flip (a : ℂ) :
    ((ofGenerator (Generator.cap (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).comp
      (ofGenerator (Generator.cup (highestWeightModule r a, false)))).eval id (fun _ _ f => f) =
      ((whiskerLeftIso ((highestWeightModule r a)ᘁ : UnrolledWeightModule r) (ρ_ _) ≪≫
          (β_ (highestWeightModule r a) _).symm :
        endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ≅
          dualPair r a a).hom) ≫
        (pivotalEvaluation (highestWeightModule r a) ≫ η_ _ _) ≫
        ((whiskerLeftIso ((highestWeightModule r a)ᘁ : UnrolledWeightModule r) (ρ_ _) ≪≫
          (β_ (highestWeightModule r a) _).symm :
        endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ≅
          dualPair r a a).inv) := by
  set V := highestWeightModule r a
  refine (eval_comp _ _ _ _).trans
    ((congrArg₂ (· ≫ ·) (eval_ofGenerator _ _ _) (eval_ofGenerator _ _ _)).trans ?_)
  obtain ⟨c, hc : c • 𝟙 V = (RibbonCategory.twist V).hom⟩ :=
    (hasScalarEnd_highestWeightModule (r := r) a).bijective_smul_id.2 (RibbonCategory.twist V).hom
  have h : ε_ V Vᘁ ≫ RibbonCategory.leftCoevaluation V =
      (β_ V Vᘁ).inv ≫ (pivotalEvaluation V ≫ η_ V Vᘁ) ≫ (β_ V Vᘁ).hom := by
    rw [pivotalEvaluation_eq_leftEvaluation, RibbonCategory.leftEvaluation,
      RibbonCategory.leftCoevaluation, ← hc, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      Category.assoc, Iso.inv_hom_id_assoc]
  show ((Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).hom ≫ ε_ V Vᘁ) ≫
      RibbonCategory.leftCoevaluation V ≫ (Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).inv =
    ((Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).hom ≫ (β_ V Vᘁ).inv) ≫
      (pivotalEvaluation V ≫ η_ V Vᘁ) ≫
        (β_ V Vᘁ).hom ≫ (Vᘁ : UnrolledWeightModule r) ◁ (ρ_ V).inv
  simp only [Category.assoc]
  rw [← Category.assoc (ε_ V Vᘁ), h]
  simp only [Category.assoc]

/-- The fusion rule with the downward strand first. -/
theorem sum_kirbyColour_eval_encircling_pair_flip {α : ℂ} (ha : a ∈ typicalParameters r)
    (hα : ∀ n : ℤ, α ≠ n) :
    ((kirbyColour r α).sum fun U z => z •
      (encircling true [(highestWeightModule r a, false), (highestWeightModule r a, true)] U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
          (fun _ _ f => f)) =
      pairFusionScalar r a •
        ((ofGenerator (Generator.cap (highestWeightModule r a, false)) :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).comp
          (ofGenerator (Generator.cup (highestWeightModule r a, false)))).eval id
            (fun _ _ f => f) := by
  rw [eval_cap_comp_cup_flip, sum_eval_encircling_conj
    (whiskerLeftIso ((highestWeightModule r a)ᘁ : UnrolledWeightModule r) (ρ_ _) ≪≫
      (β_ (highestWeightModule r a) _).symm), sum_kirbyColour_encircle _ hα
    fun b hb => sum_modifiedDim_encircle_dualPair ha hb, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Linear.smul_comp, Linear.comp_smul]
  rfl

/-- If a linear form takes on the encircled pair of a typical `V_a` the value `v` and on
multiples `k₁`, `k₂` of the maximum followed by the minimum the value `w`, then `w` is
`η λ k₁ k₂ d(a)` times `v`. -/
theorem eq_mul_of_encircled_pair {α : ℂ} (ha : a ∈ typicalParameters r) (hα : ∀ n : ℤ, α ≠ n)
    (W : (endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)]) →ₗ[ℂ] ℂ)
    {k₁ k₂ N v w : ℂ}
    {f₁ : endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))}
    {f₂ : endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))) ⟶
      endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)]}
    (hf₁ : f₁ = k₁ • (ofGenerator (Generator.cap (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ g => g))
    (hf₂ : f₂ = k₂ • (ofGenerator (Generator.cup (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ g => g))
    (hv : v = N * W ((kirbyColour r α).sum fun U z => z •
      (encircling true [(highestWeightModule r a, false), (highestWeightModule r a, true)] U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
          (fun _ _ g => g)))
    (hw : w = N * W (f₁ ≫ f₂)) :
    w = cgpEta r * cgpLambda r * (k₁ * k₂ * modifiedDim r a) * v := by
  erw [sum_kirbyColour_eval_encircling_pair_flip ha hα, eval_comp, W.map_smul, smul_eq_mul] at hv
  rw [hf₁, hf₂] at hw
  erw [Linear.smul_comp, Linear.comp_smul, W.map_smul, W.map_smul, smul_eq_mul, smul_eq_mul] at hw
  refine (hw.trans ?_).trans (congrArg (cgpEta r * cgpLambda r * (k₁ * k₂ * modifiedDim r a) * ·)
    hv).symm
  have h : ∀ z : ℂ, N * (k₁ * (k₂ * z)) = cgpEta r * cgpLambda r * (k₁ * k₂ * modifiedDim r a) *
      (N * (pairFusionScalar r a * z)) := fun z => by
    linear_combination (-(k₁ * k₂ * N * z)) * cgpEta_mul_cgpLambda_mul_pairFusionScalar ha
  exact h _

end Canon.UnrolledWeightModule

end
