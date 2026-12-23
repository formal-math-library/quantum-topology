import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Periodicity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveInjective
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Colours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Fusion
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# A Kirby colour round the points of a grading sphere

A circle with a Kirby colour of a degree without integers round the strands that leave the points
of the sphere of degree `k` factors, up to a scalar that is not zero, through the periodicity
module `σ^{-k}`, by a surjection followed by an injection.

## Main definitions

* `Canon.UnrolledWeightModule.gradingEnds`: the strands through the points of `Ŝ_k`.

## Main results

* `Canon.UnrolledWeightModule.encircle_lineModule_tensor`: a line comes out of an encircling.
* `Canon.UnrolledWeightModule.exists_factor_gradingEnds`: the factorisation.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {α : ℂ}

variable (r) in
/-- The ends of the strands through the points of the sphere of degree `k`, read upwards from the
state to the test: a strand runs downwards at a positive point. -/
def gradingEnds (k : ℤ) : List (TangleEnd (UnrolledWeightModule r)) :=
  (DecoratedSurface.gradingSlots k).map fun j =>
    (DecoratedSurface.gradingColour r k j, ![false, false, true] j)

/-- A one-dimensional factor comes out of an encircling as a scalar. -/
theorem encircle_lineModule_tensor {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {U : UnrolledWeightModule r} (hU : weightDegree g U) (m : ℤ) (X : UnrolledWeightModule r) :
    encircle U (lineModule r m ⊗ X) =
      qPow r (g.out * (m * r)) • (lineModule r m ◁ encircle U X) := by
  set c := qPow r (g.out * (m * r))
  have hmon : (β_ (lineModule r m) U).hom ≫ (β_ U (lineModule r m)).hom =
      c • 𝟙 (lineModule r m ⊗ U) := by
    rw [← cancel_epi (β_ U (lineModule r m)).hom, ← Category.assoc, monodromy_lineModule hU m,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  have h : (β_ (lineModule r m ⊗ X) U).hom ≫ (β_ U (lineModule r m ⊗ X)).hom =
      c • ((α_ (lineModule r m) X U).hom ≫
        lineModule r m ◁ ((β_ X U).hom ≫ (β_ U X).hom) ≫ (α_ (lineModule r m) X U).inv) := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hmon, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp]
    simp only [Linear.comp_smul, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  rw [encircle, h, rightPartialTrace_smul, rightPartialTrace_whiskerLeft]
  rfl

/-- The colours in a Kirby colour have its degree. -/
theorem weightDegree_of_mem_support_kirbyColour {α : ℂ} {U : UnrolledWeightModule r}
    (hU : U ∈ (kirbyColour r α).support) :
    weightDegree (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) U := by
  obtain ⟨i, -, rfl⟩ : ∃ i ∈ Finset.range r,
      highestWeightModule r (α + r - 1 - 2 * i) = U := by
    classical
    obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hU)
    exact ⟨i, hi, (Finset.mem_singleton.1 (Finsupp.support_single_subset hi')).symm⟩
  refine weightDegree_highestWeightModule (QuotientAddGroup.eq.2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨(i : ℤ) + 1 - r, ?_⟩))
  simp [hwWeight]
  ring

/-- A Kirby colour round a line beside `V_a` and its dual is a multiple of the evaluation
followed by the coevaluation. -/
theorem sum_encircle_line_pair {a : ℂ} (ha : a ∈ typicalParameters r)
    (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) :
    ((kirbyColour r α).sum fun U z => z • encircle U (lineModule r m ⊗
        (highestWeightModule r a ⊗ ((highestWeightModule r a)ᘁ : UnrolledWeightModule r)))) =
      (qPow r ((QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)).out * (m * r)) *
          pairFusionScalar r a) •
        (lineModule r m ◁ (pivotalEvaluation (highestWeightModule r a) ≫
          η_ (highestWeightModule r a) (highestWeightModule r a)ᘁ)) := by
  set g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk α
  have hdeg : ∀ U ∈ (kirbyColour r α).support, weightDegree g U := fun U hU =>
    weightDegree_of_mem_support_kirbyColour hU
  have hpair : ((kirbyColour r α).sum fun U z => z • encircle U (highestWeightModule r a ⊗
      ((highestWeightModule r a)ᘁ : UnrolledWeightModule r))) =
      pairFusionScalar r a • (pivotalEvaluation (highestWeightModule r a) ≫
        η_ (highestWeightModule r a) (highestWeightModule r a)ᘁ) := by
    rw [sum_kirbyColour_encircle _ hα fun b hb => sum_modifiedDim_encircle_dualPair ha hb,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rfl
  rw [mul_smul, ← MonoidalLinear.whiskerLeft_smul, ← hpair]
  simp only [Finsupp.sum, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [encircle_lineModule_tensor (hdeg U hU), smul_comm]

/-- The evaluation of a module with a non-zero vector is surjective. -/
lemma surjective_pivotalEvaluation {V : UnrolledWeightModule r} [Nontrivial V.obj] :
    Function.Surjective (linearMap (pivotalEvaluation V)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V.obj, φ v = 1 := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ V.obj, ψ v ≠ 0 := by
      by_contra! h0
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h0)
    exact ⟨(ψ v)⁻¹ • ψ, by simp [hψ]⟩
  have hinv : Function.Bijective (V.obj.action (Kinv ^ (r - 1)) : V.obj → V.obj) := by
    refine Function.bijective_iff_has_inverse.2 ⟨V.obj.action (K ^ (r - 1)), fun x => ?_,
      fun x => ?_⟩ <;>
    rw [← Module.End.mul_apply, ← map_mul, ← Commute.mul_pow
      (by rw [Commute, SemiconjBy, Kinv_mul_K, K_mul_Kinv])] <;>
    simp [K_mul_Kinv, Kinv_mul_K]
  obtain ⟨w, hw⟩ := hinv.2 v
  have h : linearMap (pivotalEvaluation V) (w ⊗ₜ[ℂ] φ) = (1 : ℂ) :=
    (pivotalEvaluation_tmul V w φ).trans ((congrArg φ hw).trans hφ)
  exact fun (t : ℂ) => ⟨t • (w ⊗ₜ[ℂ] φ), (map_smul (linearMap (pivotalEvaluation V)) t _).trans
    ((congrArg (fun u : ℂ => t • u) h).trans (mul_one t))⟩

/-- The dual of a one-dimensional module is the one of opposite weight. -/
theorem nonempty_lineModule_rightDual (n : ℤ) :
    Nonempty (((lineModule r n)ᘁ : UnrolledWeightModule r) ≅ lineModule r (-n)) := by
  have hc : ∀ u : UnrolledQuantumGroup.Carrier r,
      lineCharacter r n (HopfAlgebra.antipode ℂ u) = lineCharacter r (-n) u := by
    let χ : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] ℂ := AlgHom.ofLinearMap
      ((lineCharacter r n).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) (by simp)
      fun a b => by simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm]
    have h : χ = lineCharacter r (-n) := by ext <;> simp [χ, lineCharacter]
    exact fun u => congrArg (fun f => f u) h
  refine ⟨ObjectProperty.isoMk _ <| FinDimModule.isoMk
    (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).toFGModuleCatIso fun u =>
      LinearMap.ext fun (φ : Module.Dual ℂ ℂ) => ?_⟩
  show φ (lineCharacter r n (HopfAlgebra.antipode ℂ u) • (1 : ℂ)) =
    lineCharacter r (-n) u * φ (1 : ℂ)
  rw [hc, map_smul, smul_eq_mul]

/-- A Kirby colour round the strands of a grading sphere factors through the periodicity module,
whatever its degree without integers, by one surjection followed by one injection. -/
theorem exists_factor_gradingEnds (k : ℤ) :
    ∃ (e : endsObject id (gradingEnds r k) ⟶ (periodicity r).obj ⟨-k⟩)
      (m : (periodicity r).obj ⟨-k⟩ ⟶ endsObject id (gradingEnds r k)),
      Function.Surjective (linearMap e) ∧ Function.Injective (linearMap m) ∧
      ∀ α : ℂ, (∀ n : ℤ, α ≠ n) → ∃ c : ℂ, c ≠ 0 ∧
        ((kirbyColour r α).sum fun U z => z • (encircling true (gradingEnds r k) U :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
            (fun _ _ f => f)) = c • (e ≫ m) := by
  set V := highestWeightModule r (0 : ℂ)
  set n : ℤ := if Even r then -k else 2 * -k
  have hV0 : (0 : ℂ) ∈ typicalParameters r := Or.inr ⟨0, by simp⟩
  obtain ⟨h⟩ : Nonempty (endsObject id (gradingEnds r k) ≅
      lineModule r n ⊗ (V ⊗ (Vᘁ : UnrolledWeightModule r))) := by
    by_cases hk : k = 0
    · subst hk
      have hn : n = 0 := by simp [n]
      rw [hn, show gradingEnds r 0 = [(V, false), (V, true)] from rfl]
      exact ⟨whiskerLeftIso _ (ρ_ _) ≪≫ β_ _ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso lineModuleZeroIso.symm _⟩
    · rw [show gradingEnds r k = [(V, false), (lineModule r (-n), false), (V, true)] by
        simp [gradingEnds, DecoratedSurface.gradingSlots, hk, DecoratedSurface.gradingColour, n, V,
          periodicity, apply_ite Neg.neg]]
      obtain ⟨d⟩ := nonempty_lineModule_rightDual (r := r) (-n)
      exact ⟨whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ β_ _ _ ≪≫ α_ _ _ _ ≪≫
        whiskerRightIso (d ≪≫ eqToIso (by rw [neg_neg])) _⟩
  have : Nontrivial V.obj := inferInstanceAs (Nontrivial (Fin r → ℂ))
  refine ⟨h.hom ≫ lineModule r n ◁ pivotalEvaluation V ≫ (ρ_ (lineModule r n)).hom,
    (ρ_ (lineModule r n)).inv ≫ lineModule r n ◁ η_ V Vᘁ ≫ h.inv, ?_, ?_,
      fun α hα => ⟨qPow r ((QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)).out *
        (n * r)) * pairFusionScalar r 0,
      mul_ne_zero (qPow_ne_zero _ _) (pairFusionScalar_ne_zero hV0), ?_⟩⟩
  · exact ((surjective_of_epi (ρ_ (lineModule r n)).hom).comp
      (LinearMap.lTensor_surjective _ surjective_pivotalEvaluation)).comp
      (surjective_of_epi h.hom)
  · exact ((injective_of_mono h.inv).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ injective_coevaluation)).comp
      (injective_of_mono (ρ_ (lineModule r n)).inv)
  have henc : ∀ U : UnrolledWeightModule r, (encircling true (gradingEnds r k) U :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ f => f) = encircle U (endsObject id (gradingEnds r k)) := fun U => by
    rw [eval_encircling]; rfl
  have hconj : ∀ U : UnrolledWeightModule r, encircle U (endsObject id (gradingEnds r k)) =
      h.hom ≫ encircle U (lineModule r n ⊗ (V ⊗ (Vᘁ : UnrolledWeightModule r))) ≫ h.inv :=
    fun U => by rw [← Category.assoc, encircle_natural, Category.assoc, h.hom_inv_id,
      Category.comp_id]
  calc _ = h.hom ≫ ((kirbyColour r α).sum fun U z => z •
        encircle U (lineModule r n ⊗ (V ⊗ (Vᘁ : UnrolledWeightModule r)))) ≫ h.inv := by
        simp only [Finsupp.sum, henc, hconj, Preadditive.sum_comp, Preadditive.comp_sum,
          Linear.smul_comp, Linear.comp_smul]
    _ = _ := by
        rw [sum_encircle_line_pair hV0 hα, Linear.smul_comp, Linear.comp_smul]
        have key : ∀ {A P Q : UnrolledWeightModule r} (i : A ⟶ P) (f : P ⟶ Q) (j : Q ⟶ P)
            (i' : P ⟶ A) (L : UnrolledWeightModule r) (p : Q ≅ L),
            i ≫ (f ≫ j) ≫ i' = (i ≫ f ≫ p.hom) ≫ p.inv ≫ j ≫ i' := by
          intros; simp
        rw [MonoidalCategory.whiskerLeft_comp]
        exact congrArg _ (key _ _ _ _ _ (ρ_ (lineModule r n)))

end Canon.UnrolledWeightModule

end
