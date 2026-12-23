import Canon.TangleGeneral.Generation.Proofs.Members.ExtremumMember
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters
import Canon.TangleGeneral.Generation.Proofs.Steps.Minima
import Canon.TangleGeneral.Generation.Proofs.Steps.SignedReading

/-!
# The cells of the extrema

The extrema of turns with smooth starting directions are natural families of marked members in
the cell. A minimum lies in the class of one minimum, a maximum marked by a sign in the class of
one marked maximum, neither is old, and at the origins they read the turns, with the signs for
the maxima. So the readings at the origins are the inclusions of the smooth families in all.

## Main definitions

* `TangleGeneral.Generation.turnExtremum`: the marked extremum of a smooth family of turns.
* `TangleGeneral.Generation.minimumFamily`, `TangleGeneral.Generation.maximumFamily`: the cells.

## Main results

* `TangleGeneral.Generation.mem_oneMinimum_minimumFamily`,
  `TangleGeneral.Generation.mem_oneMaximum_maximumFamily`: the classes.
* `TangleGeneral.Generation.isWeakEquivalence_originTurn_minimumFamily`,
  `TangleGeneral.Generation.isWeakEquivalence_originSignedTurn_maximumFamily`: the readings at
  the origins are weak equivalences.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.DimensionOne (signOf signOf_ne_zero abs_start_le)
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.Generation

section Turns

variable {k l : ℕ} (B : C(ExtSimplex l, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ startVector (B s))

/-- The data of a member over a family of turns with smooth starting directions. -/
def turnMember : Member k l :=
  have h := exists_direction_of_mem_smoothTurnSet (L := op (SimplexCategory.mk l)) ⟨B, hB⟩
  Member.ofTurn h.choose h.choose_spec.1 (fun _ ↦ 0) contDiff_const B h.choose_spec.2

/-- Its direction is the start of the turn. -/
theorem start_turnMember (s : ExtSimplex l) (i : Fin k) :
    ((Turn.start (B s)).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc) =
      (turnMember B hB).dir s.1 i :=
  (exists_direction_of_mem_smoothTurnSet (L := op (SimplexCategory.mk l))
    ⟨B, hB⟩).choose_spec.2 s i

/-- Its direction has coordinates of absolute value at most one. -/
theorem abs_turnMember_dir_le (s : ExtSimplex l) (i : Fin k) :
    |(turnMember B hB).dir s.1 i| ≤ 1 :=
  start_turnMember B hB s i ▸ abs_start_le (B s) i.castSucc

/-- **The marked extremum of a family of turns in the cell.** -/
def turnExtremum (up : Bool) (b : C(ExtSimplex l, Bool)) : MarkedSimplex (cellLengths k) l :=
  extremumMember (turnMember B hB) up (abs_turnMember_dir_le B hB) cellLengths_eq b

/-- **The extrema of turns commute with maps of vertices.** -/
theorem turnExtremum_spatial (up : Bool) (b : C(ExtSimplex l, Bool)) {m : ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) (B' : C(ExtSimplex m, Turn 0 k))
    (hB' : ExtSimplex.IsSmooth fun s ↦ startVector (B' s)) (b' : C(ExtSimplex m, Bool))
    (hBf : ∀ s, B' s = B (ExtSimplex.map f s)) (hbf : ∀ s, b' s = b (ExtSimplex.map f s)) :
    turnExtremum B' hB' up b' = (turnExtremum B hB up b).spatial f := by
  rw [turnExtremum, turnExtremum, extremumMember_spatial]
  refine extremumMember_congr (fun s ↦ funext fun i ↦ ?_) (funext fun q ↦ funext fun i ↦ ?_) hbf
  · change (turnMember B' hB').dir s.1 i = (turnMember B hB).dir (ExtSimplex.map f s).1 i
    rw [← start_turnMember, ← start_turnMember, hBf]
  · change ((B' q.1).1 q.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) =
      ((B (ExtSimplex.map f q.1)).1 q.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)
    rw [hBf]

/-- **The turns of the extremum are the given ones.** -/
theorem turnAt_turnExtremum (up : Bool) (b : C(ExtSimplex l, Bool))
    (p : HorizontalPoint (turnExtremum B hB up b).toTangSimplex) :
    turnAt _ p = B p.1.1.2 :=
  turnAt_cellExtremum up cellLengths_eq _ _ B (start_turnMember B hB)
    (abs_turnMember_dir_le B hB) p

/-- At a horizontal point over the origin the mark pairs with the unit tangent to the sign times
the squared length of the starting direction. -/
theorem markPairing_turnExtremum (up : Bool) (b : C(ExtSimplex l, Bool))
    (p : HorizontalPoint (turnExtremum B hB up b).toTangSimplex)
    (hp : (fun j ↦ p.1.1.1 (Sum.inr j)) = 0) :
    markPairing (turnExtremum B hB up b) p.1 = signOf (b p.1.1.2) *
      ((turnMember B hB).dir p.1.1.2.1 ⬝ᵥ (turnMember B hB).dir p.1.1.2.1) := by
  have e : tangentLift (turnExtremum B hB up b).toTangSimplex (p.1, 0) = (B p.1.1.2).1 0 :=
    congrArg (fun γ : Turn 0 k ↦ γ.1 0) (turnAt_turnExtremum B hB up b p)
  have hv : (fun i ↦ ((B p.1.1.2).1 0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)) =
      DimensionOne.startVector (turnMember B hB) p.1.1.2 :=
    (turnMember B hB).turn_zero p.1.1.2
  change ((endCutoff (turnMember B hB) (fun j ↦ p.1.1.1 (Sum.inr j)) p.1.1.2 *
    signOf (b p.1.1.2)) • DimensionOne.startVector (turnMember B hB) p.1.1.2) ⬝ᵥ _ = _
  rw [hp, endCutoff_zero, one_mul, e, hv, smul_dotProduct, smul_eq_mul]
  simp [dotProduct, DimensionOne.startVector, Fin.sum_univ_castSucc]

/-- The squared length of the starting direction is positive. -/
theorem turnMember_dotProduct_pos (s : ExtSimplex l) :
    0 < (turnMember B hB).dir s.1 ⬝ᵥ (turnMember B hB).dir s.1 :=
  (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).lt_of_ne
    ((turnMember B hB).dotProduct_dir_ne_zero s).symm

end Turns

/-- **The cell of the minima**: the minima of smooth families of turns. -/
def minimumFamily (k : ℕ) : CellFamily k (smoothTurnSet 0 k : SSet.{0}) where
  member {L} z := turnExtremum (show C(ExtSimplex L.unop.len, Turn 0 k) from z.1) z.2 true
    (ContinuousMap.const _ true)
  member_map _ _ := turnExtremum_spatial _ _ _ _ _ _ _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The cell of the maxima**: the maxima of smooth families of turns, marked by their signs. -/
def maximumFamily (k : ℕ) : CellFamily k (smoothSignedTurnSet 0 k : SSet.{0}) where
  member {L} z :=
    turnExtremum (ContinuousMap.fst.comp (show C(ExtSimplex L.unop.len, Turn 0 k × Bool) from z.1))
      z.2 false (ContinuousMap.snd.comp (show C(ExtSimplex L.unop.len, Turn 0 k × Bool) from z.1))
  member_map _ _ := turnExtremum_spatial _ _ _ _ _ _ _ _ (fun _ ↦ rfl) fun _ ↦ rfl

variable (k : ℕ)

/-- The minima are centred at the origins. -/
theorem isCentred_minimumFamily : (minimumFamily k).IsCentred :=
  ⟨fun _ s ↦ origin_mem_extremumMember s, fun _ _ hx ↦ isHorizontal_extremumMember_iff hx⟩

/-- The maxima are centred at the origins. -/
theorem isCentred_maximumFamily : (maximumFamily k).IsCentred :=
  ⟨fun _ s ↦ origin_mem_extremumMember s, fun _ _ hx ↦ isHorizontal_extremumMember_iff hx⟩

variable {k} {L : SimplexCategoryᵒᵖ}

/-- **A minimum lies in the class of one minimum.** -/
theorem mem_oneMinimum_minimumFamily (u : (smoothTurnSet 0 k : SSet.{0}).obj L) :
    (oneMinimum k).Mem (K := op (HigherCat.cellIndex (k + 1) (k + 1))) (l := L)
      ((minimumFamily k).member u) :=
  (isCentred_minimumFamily k).mem_onePointSub isExactCondition_noPoint
    isLocalCondition_minimumPoint (isMemberCondition_isArcMember isExactCondition_noPoint) u
    (fun _ h ↦ h) (fun s ↦ isMinimum_extremumMember s) (isArcMember_extremumMember fun _ h ↦ h)

/-- **A marked maximum lies in the class of one maximum.** -/
theorem mem_oneMaximum_maximumFamily (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj L) :
    (oneMaximum k).Mem (K := op (HigherCat.cellIndex (k + 1) (k + 1))) (l := L)
      ((maximumFamily k).member u) :=
  (isCentred_maximumFamily k).mem_onePointSub isExactCondition_minimumPoint
    isLocalCondition_extremumPoint (isMemberCondition_isArcMember isExactCondition_minimumPoint) u
    (fun s ↦ not_isMinimum_extremumMember s)
    (fun s ↦ Or.inr ((markAt_extremumMember_origin _).symm ▸ isMaximum_extremumMember s))
    (isArcMember_extremumMember fun s ↦ not_isMinimum_extremumMember s)

/-- **The members of the maxima are not minima.** -/
theorem not_mem_minimaCurves_maximumFamily (L : SimplexCategoryᵒᵖ)
    (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj L) :
    ¬ (minimaCurves k).Mem (((maximumFamily k).cellMap.app
      (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)) :=
  (isCentred_maximumFamily k).not_mem_cellMap_id _ isLocalCondition_minimumPoint u
    (s := ExtSimplex.vertex 0) (not_isMinimum_extremumMember _)

/-- **The mark does not vanish on the tangents at the origins of the maxima.** -/
theorem markPairing_maximumFamily_ne_zero {L : SimplexCategoryᵒᵖ}
    (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    markPairing ((maximumFamily k).member u) ((isCentred_maximumFamily k).originPoint u s).1 ≠
      0 := fun e ↦
  mul_ne_zero (signOf_ne_zero _) (turnMember_dotProduct_pos _ _ s).ne'
    ((markPairing_turnExtremum _ _ false _ _ (funext fun _ ↦ rfl)).symm.trans e)

variable (k)

/-- **The minima read their turns at the origins.** -/
theorem originTurn_minimumFamily :
    (isCentred_minimumFamily k).originTurn = (smoothTurnSet 0 k).ι := by
  ext L u
  exact ContinuousMap.ext fun s ↦ turnAt_turnExtremum _ _ true _ _

/-- **The maxima read their turns and signs at the origins.** -/
theorem originSignedTurn_maximumFamily :
    (isCentred_maximumFamily k).originSignedTurn markPairing_maximumFamily_ne_zero =
      (smoothSignedTurnSet 0 k).ι := by
  ext L u
  refine ContinuousMap.ext fun s ↦ Prod.ext (turnAt_turnExtremum _ _ false _ _) ?_
  refine Bool.eq_iff_iff.2 ((markSign_eq_true_iff _ _ s).trans ?_)
  set x : C(ExtSimplex L.unop.len, Turn 0 k × Bool) := u.1
  change 0 < markPairing _ ((isCentred_maximumFamily k).originPoint u s).1 ↔ (x s).2 = true
  rw [show markPairing ((maximumFamily k).member u)
    ((isCentred_maximumFamily k).originPoint u s).1 = _ from
      markPairing_turnExtremum _ _ false _ _ (funext fun _ ↦ rfl)]
  have hpos := turnMember_dotProduct_pos (ContinuousMap.fst.comp x) u.2 s
  change 0 < signOf (x s).2 * ((turnMember (ContinuousMap.fst.comp x) u.2).dir s.1 ⬝ᵥ
    (turnMember (ContinuousMap.fst.comp x) u.2).dir s.1) ↔ _
  cases (x s).2 <;> simp [signOf, hpos, hpos.le]

/-- **The turns at the origins of the minima are all turns up to weak equivalence.** -/
theorem isWeakEquivalence_originTurn_minimumFamily :
    Canon.IsWeakEquivalence (isCentred_minimumFamily k).originTurn :=
  originTurn_minimumFamily k ▸ isWeakEquivalence_smoothTurnSet_ι 0 k

/-- **The turns with signs at the origins of the maxima are all up to weak equivalence.** -/
theorem isWeakEquivalence_originSignedTurn_maximumFamily :
    Canon.IsWeakEquivalence
      ((isCentred_maximumFamily k).originSignedTurn markPairing_maximumFamily_ne_zero) :=
  originSignedTurn_maximumFamily k ▸ isWeakEquivalence_smoothSignedTurnSet_ι 0 k

end TangleGeneral.Generation
