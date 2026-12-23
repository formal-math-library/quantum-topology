/-
Maps to the circle on the closed-up surface of a composite between empty ends.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BubbleLines

/-!
# Classes on the closed-up surface of a composite

The closed-up surface of a composite of two surfaces between empty ends is made of these two
surfaces, so a map to the circle is given by two maps which agree over the middle.  Let `χ` be `0`
or `1 / 2` on each part of the bounding surface of the middle.  There is a map over the bounding
3-manifold with lifts which end at `χ` and at `1 - χ` over the middle.  Changing a map on the second
surface by a real function adds the classes of such maps with the values of the function.

## Main definitions

* `FurtherProofs.BookValue.HasLifts`: the lifts of such a map.

## Main results

* `FurtherProofs.BookValue.exists_hasLifts`: there is one over the bounding 3-manifold.
* `FurtherProofs.BookValue.circleClass_eq_add_sum`: the class of the changed map.
-/

open Set Function Manifold AlgebraicTopology BordismB BordismB.CSig
open scoped Manifold ContDiff Topology
open BordismPresentation.Signature BordismPresentation.SignatureLayer

noncomputable section

namespace FurtherProofs.BookValue

/-- The class of an integral combination of maps. -/
theorem circleClass_add_sum {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (q : C(X, UnitAddCircle)) (a : ι → C(X, UnitAddCircle)) (m : ι → ℤ) :
    circleClass (q + ∑ i, m i • a i) = circleClass q + ∑ i, (m i : ℝ) • circleClass (a i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_left_comm, add_comm,
      ← one_zsmul (q + ∑ i ∈ s, m i • a i), circleClass_add, ih, Int.cast_one, one_smul]
    abel

variable {A A₂ : Obj} {R : Hom A A₂} {P : Hom A₂ A} {S : Hom A A}
  {a₁ : R.bordism.carrier → S.bordism.carrier} {a₂ : P.bordism.carrier → S.bordism.carrier}
  {k₁ : R.bounding.carrier → S.bounding.carrier} {k₂ : P.bounding.carrier → S.bounding.carrier}

/-- A map to the circle of the closed-up surface of a composite whose lifts on the two factors end
at `χ` and at `1 - χ` over the middle. -/
structure HasLifts (S : Hom A A) (a₁ : R.bordism.carrier → S.bordism.carrier)
    (a₂ : P.bordism.carrier → S.bordism.carrier) (χ : C(A₂.bounding.carrier, ℝ))
    (a : C(S.closed.carrier, UnitAddCircle)) (u : C(R.bordism.carrier, ℝ))
    (v : C(P.bordism.carrier, ℝ)) : Prop where
  left : ∀ p, a (S.inclBordism (a₁ p)) = u p
  right : ∀ p, a (S.inclBordism (a₂ p)) = v p
  left_out : ∀ y, u (R.bordism.outEnd y) = χ (A₂.bounding.outEnd y)
  right_in : ∀ y, v (P.bordism.inEnd y) = 1 - χ (A₂.bounding.outEnd y)

/-- There is such a map over the bounding 3-manifold. -/
theorem exists_hasLifts (hS : R.IsGluing P S a₁ a₂ k₁ k₂) (χ : C(A₂.bounding.carrier, ℝ))
    (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2) :
    ∃ a u v, circleClass a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap S)) ∧
      HasLifts S a₁ a₂ χ a u v := by
  obtain ⟨a, _, u, v, _, ha, hl, _, hu, hv, _⟩ := exists_bubble_lifts hS χ hχ
  exact ⟨a, u, v, ha, hl.2.2.1, hl.2.2.2, hu, hv⟩

section Closed

variable [IsEmpty A.bounding.carrier]

/-- Maps of the two surfaces which agree over the middle are one map of the closed-up surface. -/
theorem exists_closedComposite (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {T : Type*} [TopologicalSpace T]
    [Nonempty T] {vR : R.bordism.carrier → T} {vP : P.bordism.carrier → T} (hR : Continuous vR)
    (hP : Continuous vP) (h : ∀ y, vR (R.bordism.outEnd y) = vP (P.bordism.inEnd y)) :
    ∃ q : C(S.closed.carrier, T), (∀ p, q (S.inclBordism (a₁ p)) = vR p) ∧
      ∀ p, q (S.inclBordism (a₂ p)) = vP p := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨q, -, -, h₁, h₂⟩ := exists_compositeMap hS (vI := fun _ => t) (vO := fun _ => t)
    continuous_const hR hP continuous_const (fun y => isEmptyElim (A.bounding.outEnd y)) h
    fun y => isEmptyElim (A.bounding.outEnd y)
  exact ⟨q, h₁, h₂⟩

/-- Every point of the closed-up surface is on one of the two surfaces. -/
theorem forall_closedComposite (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {p : S.closed.carrier → Prop}
    (hR : ∀ x, p (S.inclBordism (a₁ x))) (hP : ∀ x, p (S.inclBordism (a₂ x)))
    (z : S.closed.carrier) : p z :=
  forall_closed_composite hS (fun x => isEmptyElim x) hR hP
    (fun x => isEmptyElim (show A.bounding.carrier from x)) z

/-- **The change of a map by a real function on the second surface.** -/
theorem circleClass_eq_add_sum (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {ι : Type} [Fintype ι]
    {χ : ι → C(A₂.bounding.carrier, ℝ)} {a : ι → C(S.closed.carrier, UnitAddCircle)}
    {u : ι → C(R.bordism.carrier, ℝ)} {v : ι → C(P.bordism.carrier, ℝ)}
    (ha : ∀ i, HasLifts S a₁ a₂ (χ i) (a i) (u i) (v i)) {q q' : C(S.closed.carrier, UnitAddCircle)}
    (hR : ∀ p, q' (S.inclBordism (a₁ p)) = q (S.inclBordism (a₁ p))) (ℓ : C(P.bordism.carrier, ℝ))
    (hP : ∀ p, q' (S.inclBordism (a₂ p)) = q (S.inclBordism (a₂ p)) + (ℓ p : UnitAddCircle))
    (m : ι → ℤ)
    (hm : ∀ y, ℓ (P.bordism.inEnd y) = ∑ i, m i * (1 - 2 * χ i (A₂.bounding.outEnd y))) :
    circleClass q' = circleClass q + ∑ i, (m i : ℝ) • circleClass (a i) := by
  obtain ⟨L, LR, LP⟩ := exists_closedComposite hS (vR := fun p => ∑ i, m i * u i p)
    (vP := fun p => ∑ i, m i * v i p - ℓ p) (by fun_prop) (by fun_prop) fun y => by
      rw [hm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(ha i).left_out, (ha i).right_in]
      ring
  rw [← circleClass_add_sum]
  refine circleClass_eq_of_lift L fun x => ?_
  have hsum : ∀ {f : ι → UnitAddCircle} {g : ι → ℝ}, (∀ i, f i = g i) →
      ∑ i, m i • f i = ((∑ i, m i * g i : ℝ) : UnitAddCircle) := fun {f g} h => by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (fun i => m i * g i) _).symm
    rw [h, zsmul_coe_unitAddCircle]
    rfl
  refine forall_closedComposite
    (p := fun x => (q + ∑ i, m i • a i) x = q' x + ((L x : ℝ) : UnitAddCircle)) hS ?_ ?_ x <;>
      intro p
  · rw [LR, ContinuousMap.add_apply, hR, ContinuousMap.sum_apply]
    exact congrArg _ (hsum fun i => (ha i).left p)
  · rw [LP, ContinuousMap.add_apply, hP, ContinuousMap.sum_apply, AddCircle.coe_sub, add_assoc,
      add_sub_cancel]
    exact congrArg _ (hsum fun i => (ha i).right p)

end Closed

end FurtherProofs.BookValue

end
