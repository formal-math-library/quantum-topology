import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.InverseEncircle
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.OpenHopf
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# A circle round one strand

A circle coloured by a highest weight module round one upward strand coloured by another, linked
positively or negatively, evaluates to the scalar of the open Hopf link of that sign.

## Main results

* `Canon.UnrolledWeightModule.eval_encircling_highestWeightModule`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The unit carried by a bundle of one strand drops out of two crossings with it. -/
lemma overUnder_tensorUnit (V U : UnrolledWeightModule r) (o : Bool) :
    overUnder (V ⊗ 𝟙_ (UnrolledWeightModule r)) U o ≫ overUnder U (V ⊗ 𝟙_ _) o =
      (ρ_ V).hom ▷ U ≫ (overUnder V U o ≫ overUnder U V o) ≫ (ρ_ V).inv ▷ U := by
  cases o <;> simp only [overUnder]
  · rw [← Category.assoc ((ρ_ V).hom ▷ U), ← Category.assoc ((ρ_ V).hom ▷ U),
      BraidedCategory.braiding_inv_naturality_left, Category.assoc, Category.assoc,
      ← BraidedCategory.braiding_inv_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [← Category.assoc ((ρ_ V).hom ▷ U), ← Category.assoc ((ρ_ V).hom ▷ U),
      BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc,
      ← BraidedCategory.braiding_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A circle coloured `V_α` round one upward strand coloured `V_β` is a scalar: `∑ q^(β ν)` over
the weights `ν` of `V_α` when linked positively, `∑ q^(-β ν)` when linked negatively. -/
theorem eval_encircling_highestWeightModule (o : Bool) (α β : ℂ) :
    (SlicedTangle.encircling o [(highestWeightModule r β, true)] (highestWeightModule r α) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ f => f) =
      (∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))) •
        𝟙 (endsObject id [((highestWeightModule r β : UnrolledWeightModule r), true)]) := by
  rw [SlicedTangle.eval_encircling]
  set V := highestWeightModule r β
  set U := highestWeightModule r α
  refine (congrArg (rightPartialTrace U) (overUnder_tensorUnit V U o)).trans ?_
  refine (rightPartialTrace_naturality _ _ _).trans ?_
  have h : rightPartialTrace U (overUnder V U o ≫ overUnder U V o) =
      (∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))) • 𝟙 V := by
    cases o
    · exact rightPartialTrace_inverseDoubleBraiding β α
    · exact rightPartialTrace_doubleBraiding β α
  rw [h]
  set x := ∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))
  show (ρ_ V).hom ≫ (x • 𝟙 V) ≫ (ρ_ V).inv = x • 𝟙 (V ⊗ 𝟙_ (UnrolledWeightModule r))
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

end Canon.UnrolledWeightModule
end
