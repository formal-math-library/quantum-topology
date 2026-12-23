import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletEncircle
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Modularity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# A Kirby colour round two opposite strands

A circle with a Kirby colour of a degree without integers round an upward strand `V_a` and a
downward strand `V_a` beside it, for a typical parameter, evaluates to a non-zero multiple of a
maximum followed by a minimum.

## Main results

* `Canon.UnrolledWeightModule.sum_kirbyColour_eval_encircling_pair`: the fusion rule.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {a c α : ℂ}

variable (r) in
/-- The scalar of the fusion rule at `V_a`: `ζ / d(a)`, taken twice for even `r`. -/
def pairFusionScalar (a : ℂ) : ℂ :=
  (r / halfOrder r : ℕ) * (modularityParameter r / modifiedDim r a)

lemma halfOrder_pos : 0 < halfOrder r := by
  have := Nat.AtLeastTwo.prop (n := r)
  rw [halfOrder]; split_ifs <;> omega

/-- The scalar of the fusion rule is not zero. -/
theorem pairFusionScalar_ne_zero (ha : a ∈ typicalParameters r) : pairFusionScalar r a ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.2 (Nat.div_ne_zero_iff.2 ⟨halfOrder_pos.ne', ?_⟩))
    (div_ne_zero modularityParameter_ne_zero (modifiedDim_ne_zero ha))
  rw [halfOrder]; split_ifs <;> omega

/-- A sum over the `r` colours of a Kirby colour, taken in blocks of `r'` colours. -/
lemma sum_kirbyColour_encircle (W : UnrolledWeightModule r) (hα : ∀ n : ℤ, α ≠ n) {X : W ⟶ W}
    (hX : ∀ b : ℂ, (∀ n : ℤ, b ≠ n) → ∑ l ∈ range (halfOrder r), modifiedDim r (b + 2 * l) •
      encircle (highestWeightModule r (b + 2 * l)) W = X) :
    ((kirbyColour r α).sum fun U z => z • encircle U W) = (r / halfOrder r : ℕ) • X := by
  set b : ℂ := α - r + 1 with hb
  have hb' : ∀ j n : ℤ, b + j ≠ n := fun j n h =>
    hα (n + r - 1 - j) (by rw [hb] at h; push_cast; linear_combination h)
  have hblock : ∀ q : ℕ, ∑ i ∈ range (q * halfOrder r),
      modifiedDim r (b + 2 * i) • encircle (highestWeightModule r (b + 2 * i)) W = q • X := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, sum_range_add, ih, add_smul, one_smul]
      refine congrArg (q • X + ·) ?_
      rw [← hX (b + 2 * (q * halfOrder r : ℕ))
        (fun n h => hb' (2 * (q * halfOrder r : ℕ)) n (by push_cast at h ⊢; exact h))]
      refine sum_congr rfl fun l _ => ?_
      rw [show b + 2 * ((q * halfOrder r + l : ℕ) : ℂ) =
        b + 2 * (q * halfOrder r : ℕ) + 2 * l by push_cast; ring]
  have hr : r / halfOrder r * halfOrder r = r := by
    refine Nat.div_mul_cancel ?_
    rw [halfOrder]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      exact ⟨2, by omega⟩
    · exact dvd_rfl
  rw [← hblock, hr, kirbyColour_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [show α + r - 1 - 2 * ((r - 1 - i : ℕ) : ℂ) = b + 2 * i by
    rw [hb, Nat.cast_sub (show i ≤ r - 1 by omega), Nat.cast_sub (show 1 ≤ r by omega)]
    push_cast; ring]

/-- A circle round a pair of opposite strands is the encircling of `V ⊗ W*`. -/
lemma eval_encircling_pair (V W U : UnrolledWeightModule r) :
    (encircling true [(V, true), (W, false)] U :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ f => f) =
      V ◁ (ρ_ (Wᘁ : UnrolledWeightModule r)).hom ≫ encircle U (V ⊗ (Wᘁ : UnrolledWeightModule r)) ≫
        V ◁ (ρ_ (Wᘁ : UnrolledWeightModule r)).inv := by
  rw [eval_encircling, ← Category.assoc, encircle_natural, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]
  rfl

/-- A maximum followed by a minimum is the evaluation followed by the coevaluation. -/
lemma eval_cap_comp_cup (V : UnrolledWeightModule r) :
    ((ofGenerator (Generator.cap (V, true)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).comp
        (ofGenerator (Generator.cup (V, true)))).eval id (fun _ _ f => f) =
      V ◁ (ρ_ (Vᘁ : UnrolledWeightModule r)).hom ≫ (pivotalEvaluation V ≫ η_ V Vᘁ) ≫
        V ◁ (ρ_ (Vᘁ : UnrolledWeightModule r)).inv := by
  refine (eval_comp _ _ _ _).trans ((congrArg₂ (· ≫ ·) (eval_ofGenerator _ _ _)
    (eval_ofGenerator _ _ _)).trans ?_)
  rw [pivotalEvaluation_eq_leftEvaluation]
  simp only [Category.assoc]
  exact Category.assoc _ _ _

/-- A sum of circles round a pair of opposite strands is the sum of the encirclings. -/
lemma sum_eval_encircling_pair (V W : UnrolledWeightModule r) (Ω : UnrolledWeightModule r →₀ ℂ) :
    (Ω.sum fun U z => z • (encircling true [(V, true), (W, false)] U :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ f => f)) =
      V ◁ (ρ_ (Wᘁ : UnrolledWeightModule r)).hom ≫
        (Ω.sum fun U z => z • encircle U (V ⊗ (Wᘁ : UnrolledWeightModule r))) ≫
        V ◁ (ρ_ (Wᘁ : UnrolledWeightModule r)).inv := by
  simp only [Finsupp.sum, eval_encircling_pair, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]
  rfl

/-- The fusion rule: a Kirby colour round `V_a` upward and `V_a` downward evaluates to a multiple
of a maximum followed by a minimum. -/
theorem sum_kirbyColour_eval_encircling_pair (ha : a ∈ typicalParameters r)
    (hα : ∀ n : ℤ, α ≠ n) :
    ((kirbyColour r α).sum fun U z => z •
      (encircling true [(highestWeightModule r a, true), (highestWeightModule r a, false)] U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
          (fun _ _ f => f)) =
      pairFusionScalar r a •
        ((ofGenerator (Generator.cap (highestWeightModule r a, true)) :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).comp
          (ofGenerator (Generator.cup (highestWeightModule r a, true)))).eval id
            (fun _ _ f => f) := by
  rw [sum_eval_encircling_pair, eval_cap_comp_cup, sum_kirbyColour_encircle _ hα
    fun b hb => sum_modifiedDim_encircle_dualPair ha hb, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Linear.smul_comp, Linear.comp_smul]
  rfl

end Canon.UnrolledWeightModule

end
