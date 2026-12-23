import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.BlowUp
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# Blowing down a circle round a bundle

A bundle of strands whose degree is no integer, encircled by a circle of framing `±1` that carries
a Kirby colour of that degree, evaluates to `Δ±` times the bundle given a full turn of the other
sign.

## Main results

* `Canon.UnrolledWeightModule.sum_eval_encircling_plus`
* `Canon.UnrolledWeightModule.sum_eval_encircling_minus`
* `Canon.UnrolledWeightModule.weightDegree_endsObject`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open SlicedTangle Skein.RibbonLevel

universe w w'

variable {r : ℕ} [r.AtLeastTwo] {κ : Type w} {F : κ → UnrolledWeightModule r}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}

/-- A bundle has the sum of the degrees of its ends. -/
theorem weightDegree_endsObject {g : κ → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (s : List (TangleEnd κ)) (h : ∀ a ∈ s, weightDegree (g a.1) (F a.1)) :
    weightDegree (s.map fun a => if a.2 then g a.1 else -g a.1).sum (endsObject F s) := by
  induction s with
  | nil =>
    intro μ hμ
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hH : (𝟙_ (UnrolledWeightModule r)).obj.action UnrolledQuantumGroup.H x = 0 := by
      show algebraMap ℂ (Module.End ℂ ℂ)
        (Coalgebra.counit (UnrolledQuantumGroup.H : UnrolledQuantumGroup.Carrier r)) x = _
      simp only [UnrolledQuantumGroup.counit_H, map_zero]
      rfl
    rcases smul_eq_zero.1 ((Module.End.mem_eigenspace_iff.1 hx).symm.trans hH) with h | h
    · rw [h]; rfl
    · exact absurd h hx0
  | cons a s ih =>
    refine weightDegree_tensor ?_ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨c, b⟩ := a
    cases b
    · exact weightDegree_rightDual (h _ List.mem_cons_self)
    · exact h _ List.mem_cons_self

/-- A twist that is a scalar on the closed factor comes out of a partial trace. -/
lemma rightPartialTrace_comp_scalar {W U : UnrolledWeightModule r} (f : W ⊗ U ⟶ W ⊗ U)
    {u : U ⟶ U} {c : ℂ} (hu : u = c • 𝟙 U) :
    rightPartialTrace U (f ≫ W ◁ u) = c • rightPartialTrace U f := by
  rw [hu, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Category.comp_id, rightPartialTrace_smul]

variable {s : List (TangleEnd κ)} {α : ℂ} {col : UnrolledWeightModule r → κ}
  {θ : UnrolledWeightModule r → ℂ}

/-- The blow-up value of a bundle and a circle of framing `+1`, the framing entering as the twist
scalars `θ` of the colours of the circle. -/
theorem sum_eval_encircling_plus (hα : ∀ n : ℤ, α ≠ n)
    (hV : weightDegree (QuotientAddGroup.mk α) (endsObject F s))
    (hcol : ∀ U ∈ (kirbyColour r α).support, F (col U) = U)
    (hθ : ∀ U ∈ (kirbyColour r α).support, (RibbonCategory.twist U).hom = θ U • 𝟙 U) :
    ((kirbyColour r α).sum fun U c =>
        (c * θ U) • (encircling false s (col U) : SlicedTangle κ Coupon s s).eval F G) =
      deltaPlus r • (⟨fullTurnWord false s, isPath_fullTurnWord false s⟩ :
        SlicedTangle κ Coupon s s).eval F G := by
  rw [eval_fullTurn_neg F G s, ← cancel_epi (RibbonCategory.twist (endsObject F s)).hom,
    Linear.comp_smul, Iso.hom_inv_id, ← sum_encircledPlus_of_weightDegree hα hV]
  simp only [encircledPlus, Finsupp.sum, Preadditive.comp_sum, Linear.comp_smul]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [eval_encircling, hcol U hU, encircledPlusBy, ← Category.assoc ((β_ U _).inv),
    rightPartialTrace_comp_scalar _ (hθ U hU), Linear.comp_smul, smul_smul]

/-- The blow-up value of a bundle and a circle of framing `-1`, the framing entering as the
scalars `θ` of the inverse twists of the colours of the circle. -/
theorem sum_eval_encircling_minus (hα : ∀ n : ℤ, α ≠ n)
    (hV : weightDegree (QuotientAddGroup.mk α) (endsObject F s))
    (hcol : ∀ U ∈ (kirbyColour r α).support, F (col U) = U)
    (hθ : ∀ U ∈ (kirbyColour r α).support, (RibbonCategory.twist U).inv = θ U • 𝟙 U) :
    ((kirbyColour r α).sum fun U c =>
        (c * θ U) • (encircling true s (col U) : SlicedTangle κ Coupon s s).eval F G) =
      deltaMinus r • (⟨fullTurnWord true s, isPath_fullTurnWord true s⟩ :
        SlicedTangle κ Coupon s s).eval F G := by
  rw [eval_fullTurn_pos F G s, ← cancel_epi (RibbonCategory.twist (endsObject F s)).inv,
    Linear.comp_smul, Iso.inv_hom_id, ← sum_encircledMinus_of_weightDegree hα hV]
  simp only [encircledMinus, Finsupp.sum, Preadditive.comp_sum, Linear.comp_smul]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [eval_encircling, hcol U hU, encircledMinusBy, ← Category.assoc ((β_ _ U).hom),
    rightPartialTrace_comp_scalar _ (hθ U hU), Linear.comp_smul, smul_smul]

end Canon.UnrolledWeightModule

end
