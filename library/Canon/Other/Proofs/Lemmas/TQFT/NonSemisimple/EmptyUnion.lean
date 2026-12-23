import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts

/-!
# Disjoint unions with empty cobordisms

A cobordism out of an empty surface, with its outgoing surface read as its union with an empty
one, is the disjoint union of itself with every empty cobordism without weight, on either side.
Changing the empty surface it is entered from and back changes nothing.

## Main results

* `Canon.DecoratedCobordism.isDisjointUnion_emptyRight`, `isDisjointUnion_emptyLeft`;
* `Canon.DecoratedCobordism.isDiffeomorphic_changeEmptyIn`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {E S A B : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty B.surface.carrier]

omit [IsEmpty B.surface.carrier] in
private lemma strandsAlong_empty (N : DecoratedCobordism A B) [IsEmpty N.Carrier] {X : Type}
    [TopologicalSpace X] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 1)) X] (f : N.Carrier → X) :
    N.graph.strandsAlong (collarModel 2) f univ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨e, t, _, _, _⟩ ↦ isEmptyElim (N.graph.curve e t)

omit [IsEmpty B.surface.carrier] in
private lemma couponsAlong_empty (N : DecoratedCobordism A B) [IsEmpty N.Carrier] {X : Type}
    (f : N.Carrier → X) : N.graph.couponsAlong f = ∅ :=
  have : IsEmpty (Fin N.graph.numCoupons) := Function.isEmpty fun c ↦ N.graph.coupon c 0
  range_eq_empty _

/-- With an empty cobordism on the right. -/
theorem isDisjointUnion_emptyRight (W : DecoratedCobordism E S) (N : DecoratedCobordism A B)
    [IsEmpty N.Carrier] (hN : N.weight = 0) [IsEmpty (E.disjointUnion A).surface.carrier] :
    IsDisjointUnion W N
      ((W.relabel (Relabelling.sumEmpty S B).symm).changeEmptyIn (B := E.disjointUnion A)) := by
  let φ := (Diffeomorph.sumEmpty (collarModel 2) W.Carrier (M' := N.Carrier) ∞).symm
  refine ⟨(show W.weight = W.weight + N.weight by rw [hN, add_zero]), φ,
    (isOrientationPreserving_sumEmpty (M' := N.Carrier) W.bordism.orientation N.bordism.orientation
      (by simp : (∞ : ℕ∞ω) ≠ 0)).symm_diffeomorph, isEmptyElim, ?_, ?_, ?_, ?_,
    ⟨ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩,
    ⟨isEmptyElim, continuous_of_discreteTopology⟩, fun p ↦ isEmptyElim p.1, fun p ↦ isEmptyElim p.1,
    (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
      (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm⟩
  · rintro (y | y)
    exacts [rfl, isEmptyElim y]
  · show Sum.inl '' W.graph.image = _
    rw [Set.eq_empty_of_isEmpty N.graph.image, image_empty, union_empty]
  · rw [couponsAlong_empty N, union_empty]
    rfl
  · rw [strandsAlong_empty N, union_empty]
    rfl
  · rintro p (⟨x, -, -⟩ | ⟨x, hx, e⟩)
    · exact isEmptyElim x
    · exact Or.inr ⟨(Relabelling.sumEmpty S B).symm.toDiffeomorph x,
      (Relabelling.sumEmpty S B).symm.range_basePoint.le ⟨x, hx, rfl⟩,
        (congrArg W.bordism.outFace ((Relabelling.sumEmpty S B).symm.toDiffeomorph.symm_apply_apply
          x)).trans e⟩
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_)
    exact RelativeCohomologyOne.map_id W.omega

/-- With an empty cobordism on the left. -/
theorem isDisjointUnion_emptyLeft (W : DecoratedCobordism E S) (N : DecoratedCobordism A B)
    [IsEmpty N.Carrier] (hN : N.weight = 0) [IsEmpty (A.disjointUnion E).surface.carrier] :
    IsDisjointUnion N W
      ((W.relabel (Relabelling.ofEmptyLeft B S)).changeEmptyIn (B := A.disjointUnion E)) := by
  let φ := ((Diffeomorph.sumComm (collarModel 2) N.Carrier ∞ W.Carrier).trans
    (Diffeomorph.sumEmpty (collarModel 2) W.Carrier (M' := N.Carrier) ∞)).symm
  refine ⟨(show W.weight = N.weight + W.weight by rw [hN, zero_add]), φ, ?_, isEmptyElim, ?_, ?_,
    ?_, ?_,
    ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun p ↦ isEmptyElim p.1,
      fun p ↦ isEmptyElim p.1, (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
        (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm⟩,
    ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · exact ((isOrientationPreserving_sumEmpty (M' := N.Carrier) W.bordism.orientation
      N.bordism.orientation (by simp : (∞ : ℕ∞ω) ≠ 0)).comp (isOrientationPreserving_sumComm _ _)
      ((Diffeomorph.sumEmpty (collarModel 2) _ (M' := N.Carrier) ∞).mdifferentiable (by simp))
      ((Diffeomorph.sumComm (collarModel 2) _ ∞ _).mdifferentiable (by simp))).symm_diffeomorph
  · rintro (y | y)
    exacts [isEmptyElim y, rfl]
  · show Sum.inr '' W.graph.image = _
    rw [Set.eq_empty_of_isEmpty N.graph.image, image_empty, empty_union]
  · rw [couponsAlong_empty N, empty_union]
    rfl
  · rw [strandsAlong_empty N, empty_union]
    rfl
  · rintro p (⟨x, -, -⟩ | ⟨x, hx, e⟩)
    · exact isEmptyElim x
    · exact Or.inr ⟨(Relabelling.ofEmptyLeft B S).toDiffeomorph x,
      (Relabelling.ofEmptyLeft B S).range_basePoint.le ⟨x, hx, rfl⟩,
        (congrArg W.bordism.outFace ((Relabelling.ofEmptyLeft B S).toDiffeomorph.symm_apply_apply
          x)).trans e⟩
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_)
    exact RelativeCohomologyOne.map_id W.omega

omit [IsEmpty B.surface.carrier] in
/-- Entering from another empty surface and back changes nothing. -/
theorem isDiffeomorphic_changeEmptyIn [IsEmpty A.surface.carrier] (W : DecoratedCobordism E S) :
    ((W.changeEmptyIn (B := A)).changeEmptyIn (B := E)).IsDiffeomorphic W := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, isEmptyElim, fun _ ↦ rfl,
    W.graph.isCarriedBy_id, ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, -, -⟩ | hp)
    exacts [isEmptyElim x, Or.inr hp]
  · exact (RelativeCohomologyOne.map_map (ContinuousMap.id W.Complement) _
      (ContinuousMap.id W.Complement) _ W.omega).symm

omit [IsEmpty B.surface.carrier] in
/-- Entering from the same empty surface changes nothing. -/
theorem isDiffeomorphic_changeEmptyIn_self (W : DecoratedCobordism E S) :
    (W.changeEmptyIn (B := E)).IsDiffeomorphic W := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, isEmptyElim, fun _ ↦ rfl,
    W.graph.isCarriedBy_id, ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, -, -⟩ | hp)
    exacts [isEmptyElim x, Or.inr hp]
  · rfl

end Canon.DecoratedCobordism

end
