import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.FusionConstant
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkValue

/-!
# The trace on a pair with the downward strand first

The modified trace of a maximum followed by a minimum on `V_a` downward and upward is `d(a)`, as
on the mirrored pair.

## Main results

* `Canon.UnrolledWeightModule.typicalTrace_cap_comp_cup_flip`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open SlicedTangle ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo] {a : ℂ}

/-- The trace of a maximum followed by a minimum on a downward and an upward strand `V_a` is the
modified dimension. -/
theorem typicalTrace_cap_comp_cup_flip (ha : a ∈ typicalParameters r)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id
      [(highestWeightModule r a, false), (highestWeightModule r a, true)])) :
    typicalTrace r _ hS
      ((ofGenerator (Generator.cap (highestWeightModule r a, false)) :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          [(highestWeightModule r a, false), (highestWeightModule r a, true)] []).eval id
            (fun _ _ f => f) ≫
        (ofGenerator (Generator.cup (highestWeightModule r a, false)) :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
            [] [(highestWeightModule r a, false), (highestWeightModule r a, true)]).eval id
              (fun _ _ f => f)) = modifiedDim r a := by
  set V := highestWeightModule r a
  let E : endsObject id [(V, false), (V, true)] ≅ dualPair r a a :=
    whiskerLeftIso (Vᘁ : UnrolledWeightModule r) (ρ_ _) ≪≫ (β_ V _).symm
  let E' : endsObject id [(V, true), (V, false)] ≅ dualPair r a a := whiskerLeftIso _ (ρ_ _)
  have hI := isObjectIdeal_rightIdealGeneratedBy (idealGenerator r)
  have hD : rightIdealGeneratedBy (idealGenerator r) (dualPair r a a) :=
    hI.of_retract { i := E.inv, r := E.hom, retract := E.inv_hom_id } hS
  have hS' : rightIdealGeneratedBy (idealGenerator r) (endsObject id [(V, true), (V, false)]) :=
    hI.of_retract { i := E'.hom, r := E'.inv, retract := E'.hom_inv_id } hD
  set Z := pivotalEvaluation V ≫ η_ V Vᘁ
  have h : typicalTrace r _ hS (E.hom ≫ Z ≫ E.inv) = typicalTrace r _ hD Z := by
    rw [isModifiedTrace_typicalTrace.cyclic hS hD, Category.assoc, E.inv_hom_id, Category.comp_id]
  have h' : typicalTrace r _ hS' (E'.hom ≫ Z ≫ E'.inv) = typicalTrace r _ hD Z := by
    rw [isModifiedTrace_typicalTrace.cyclic hS' hD, Category.assoc, E'.inv_hom_id,
      Category.comp_id]
  refine (congrArg (typicalTrace r _ hS) (((eval_comp _ _ _ _).symm.trans
    (eval_cap_comp_cup_flip a)))).trans (h.trans (h'.symm.trans ?_))
  refine (congrArg (typicalTrace r _ hS') ?_).trans (typicalTrace_cap_comp_cup ha hS')
  exact (eval_cap_comp_cup V).symm.trans (eval_comp _ _ _ _)

end Canon.UnrolledWeightModule

end
