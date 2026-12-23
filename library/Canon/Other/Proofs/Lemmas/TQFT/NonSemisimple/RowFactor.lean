import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleBlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Factor
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphere

/-!
# A row of ends factors through the rows of grading spheres

The identity of a row of ends with signed degrees of sum zero, the first of them no integer, can be
replaced before morphisms to the unit and after circles with Kirby colours by a sum of pairs of
coupons through the rows of the grading spheres.

## Main results

* `Canon.SphereRow.exists_factor`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

namespace UnrolledWeightModule

/-- The row of a grading sphere is `σ^(-k) ⊗ (V₀ ⊗ V₀*)`. -/
theorem nonempty_endsObject_gradingEnds (k : ℤ) :
    Nonempty (endsObject id (gradingEnds r k) ≅ (periodicity r).obj ⟨-k⟩ ⊗ dualPair r 0 0) := by
  by_cases hk : k = 0
  · subst hk
    obtain ⟨e⟩ := periodicity_obj_zero (r := r)
    refine ⟨whiskerLeftIso _ (ρ_ _) ≪≫ β_ _ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso ?_ _⟩
    exact e.symm ≪≫ eqToIso (by simp)
  · rw [gradingEnds, DecoratedSurface.gradingSlots, if_neg hk]
    exact nonempty_endsObject_periodicity_down 0 0 k

/-- A bundle has the sum of the degrees of its ends, chosen end by end. -/
theorem weightDegree_endsObject_ofFn : ∀ {n : ℕ}
    (a : Fin n → TangleEnd (UnrolledWeightModule r))
    (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), (∀ j, weightDegree (g j) (a j).1) →
      weightDegree (∑ j, if (a j).2 then g j else -g j) (endsObject id (List.ofFn a))
  | 0, a, g, _ => by
    simpa using weightDegree_endsObject (r := r) (F := id) (g := fun _ => 0) [] (by simp)
  | n + 1, a, g, h => by
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    refine weightDegree_tensor ?_
      (weightDegree_endsObject_ofFn (fun j => a j.succ) (fun j => g j.succ) fun j => h j.succ)
    rcases e : a 0 with ⟨c, b⟩
    have h0 := h 0
    rw [e] at h0
    cases b
    · exact weightDegree_rightDual h0
    · exact h0

end UnrolledWeightModule

namespace SphereRow

open SlicedTangle

variable (R : SphereRow r)

/-- A row whose first end has no integral degree factors through the rows of grading spheres: a
sum of pairs of coupons acts as the identity before every morphism to the unit and after the
circles with a Kirby colour. -/
theorem exists_factor (h₀ : 0 < R.ends.length)
    (hg : ∀ n : ℤ, R.degree ⟨0, h₀⟩ ≠ QuotientAddGroup.mk (n : ℂ)) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ)
      (p : ∀ i, endsObject id R.ends ⟶ endsObject id (gradingEnds r (k i)))
      (q : ∀ i, endsObject id (gradingEnds r (k i)) ⟶ endsObject id R.ends),
      (∀ x : endsObject id R.ends ⟶ endsObject id [], (∑ i, p i ≫ q i) ≫ x = x) ∧
        ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
          ((kirbyColour r α).sum fun U z => z • (encircling true R.ends U :
              SlicedTangle (UnrolledWeightModule r) (CouponColour
                (UnrolledWeightModule r)) _ _).eval
                id (fun _ _ f => f)) ≫ ∑ i, p i ≫ q i =
            (kirbyColour r α).sum fun U z => z • (encircling true R.ends U :
              SlicedTangle (UnrolledWeightModule r) (CouponColour
                (UnrolledWeightModule r)) _ _).eval
                id (fun _ _ f => f) := by
  obtain ⟨m, hm⟩ : ∃ m, R.ends.length = m + 1 := ⟨R.ends.length - 1, by omega⟩
  let a : Fin (m + 1) → TangleEnd (UnrolledWeightModule r) := fun j =>
    R.ends.get (Fin.cast hm.symm j)
  let d : Fin (m + 1) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun j => R.degree (Fin.cast hm.symm j)
  have hd : ∀ j, weightDegree (d j) (a j).1 := fun j => R.weightDegree_degree _
  have hsum : ∑ j, (if (a j).2 then d j else -d j) = 0 :=
    (Equiv.sum_comp (finCongr hm.symm) fun j =>
      if (R.ends.get j).2 then R.degree j else -R.degree j).trans R.sum_signedDegree
  have hends : R.ends = a 0 :: List.ofFn fun j => a j.succ := by
    rw [← List.ofFn_succ]
    exact (List.ofFn_get R.ends).symm.trans (List.ofFn_congr hm _)
  let s := if (a 0).2 then d 0 else -d 0
  have hs : ∀ n : ℤ, s ≠ QuotientAddGroup.mk (n : ℂ) := fun n h => by
    have hd0 : d 0 = R.degree ⟨0, h₀⟩ := rfl
    simp only [s] at h
    split_ifs at h
    · exact hg n (hd0 ▸ h)
    · exact hg (-n) (hd0 ▸ (by rw [Int.cast_neg, QuotientAddGroup.mk_neg, ← h, neg_neg]))
  have hX : weightDegree s (endObject id (a 0)) := by
    have h0 := hd 0
    show weightDegree (if (a 0).2 then d 0 else -d 0) _
    rcases e : a 0 with ⟨c, b⟩
    rw [e] at h0
    cases b
    · exact weightDegree_rightDual h0
    · exact h0
  have hY : weightDegree (-s) (endsObject id (List.ofFn fun j => a j.succ)) := by
    refine (congrArg (weightDegree · _) ?_).mp
      (weightDegree_endsObject_ofFn (fun j => a j.succ) (fun j => d j.succ) fun j => hd j.succ)
    rw [Fin.sum_univ_succ] at hsum
    exact (neg_eq_of_add_eq_zero_right hsum).symm
  obtain ⟨ι, hι, n, p, q, hx, hα⟩ :=
    exists_factor_periodicity_dualPair hs hX hY (eqToIso (congrArg (endsObject id) hends))
  let e := fun i => (nonempty_endsObject_gradingEnds (r := r) (-n i)).some ≪≫
    whiskerRightIso (eqToIso (congrArg (fun l : ℤ => (periodicity r).obj ⟨l⟩) (neg_neg (n i)))) _
  refine ⟨ι, hι, fun i => -n i, fun i => p i ≫ (e i).inv, fun i => (e i).hom ≫ q i,
    fun x => ?_, fun α hα' => ?_⟩
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact hx x
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [sum_eval_encircling_conj (Iso.refl (endsObject id R.ends))]
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    exact hα α hα'

end SphereRow

end Canon

end
