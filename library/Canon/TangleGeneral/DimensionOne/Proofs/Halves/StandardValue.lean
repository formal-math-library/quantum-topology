import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CurveReading
import Canon.TangleGeneral.Generation.Proofs.SignedProjection

/-!
# The standard point drawn in the cell

The configuration of one point at the origin with radius one half, an extremum, in standard
intervals is drawn as the extremum of the turns: the minimum marked positively, the maximum marked
with the sign of the turns.  So the cells of the standard points go to the cells of the extrema.

## Main results

* `TangleGeneral.DimensionOne.halfMember_eq_extremumMember`: the standard value.
* `TangleGeneral.DimensionOne.shiftedMember_eq_minimum`, `shiftedMember_eq_maximum`: at the start
  of the edge, in the cell, they are the members of the two cell families.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex points)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

section Standard

variable {k l : ℕ} {K : Fin (k + 1) → SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (B : C(ExtSimplex l, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))
  (J : IntSimplex (K (Fin.last k)).len l)
  (hJ : ∀ (s : ExtSimplex l) j, 0 < J.a j s ∨ J.b j s < 0)
  (sgn : C(ExtSimplex l, Bool)) (up : Bool)
  (hI : ∀ i : Fin (k + 0), σ.I i = standardIntervals (K i.castSucc).len l)
  (hJs : J = standardIntervals (K (Fin.last k)).len l)
  (hM : ∀ x, x ∈ σ.M ↔ x.2.1 = 0)
  (hlab : ∀ q, σ.label q = (Sum.inr up, 1 / 2))

include hM in
/-- The standard configuration has one point, the origin. -/
theorem exists_forall_eq_of_standard :
    ∃ p : HalfPoint σ, (∀ s, p.1.toFun s = 0) ∧ ∀ q, q = p :=
  ⟨⟨⟨fun _ ↦ 0, ExtSimplex.isSmooth_const _⟩, mem_sections.2 fun _ ↦ (hM _).2 rfl⟩,
    fun _ ↦ rfl,
    fun q ↦ Subtype.ext (ExtCurve.ext (funext fun s ↦ (hM _).1 (mem_sections.1 q.2 s)))⟩

include hI hJs in
/-- Its intervals of the space and of the time are standard. -/
theorem halfIntervals_standard :
    halfIntervals (σ := σ) J = fun i ↦ standardIntervals (K i).len l := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [halfIntervals, hJs]
  | cast i => simp [halfIntervals, hI]

variable (hk : ∀ i, (K i).len = 1)

include hI hJs hlab in
/-- The piece of the origin is the extremum. -/
theorem pointTangle_eq_cellExtremum (p : HalfPoint σ) (hp : ∀ s, p.1.toFun s = 0) :
    pointTangle hm B hB J hJ p =
      cellExtremum (turnMember B hB) up (abs_turnMember_dir_le B hB) hk := by
  have hcol : pointColour p = Sum.inr up := congrArg Prod.fst (hlab _)
  have hr : ∀ s : ExtSimplex l, pointRadius hm p s.1 = 1 / 2 := fun s ↦
    (pointRadius_apply hm p s).trans (congrArg Prod.snd (hlab _))
  have hc : ∀ s : ExtSimplex l, pointCentre p s.1 = 0 := fun s ↦
    (pointCentre_apply p s).trans (hp s)
  have hI' := halfIntervals_standard J hI hJs
  have hP := isPlaced_standardIntervals (turnMember B hB) up (abs_turnMember_dir_le B hB) hk
  rw [← hI'] at hP
  refine (Generation.Curve.tangle_congr _ (C' := extremumCurve (turnMember B hB) up) ?_ ?_ _
    hP).trans (Curve.tangle_congr_intervals _ hI' hP _)
  · intro τ s
    funext i
    simp only [pointPiece, hcol, halfPiece]
    induction i using Fin.lastCases with
    | cast i => simp [extremumAt_path_castSucc, extremumCurve_path_castSucc, hc, hr]
    | last => simp [extremumAt_path_last, extremumCurve_path_last, hr]
  · funext q
    obtain ⟨τ, s, t⟩ := q
    simp only [pointPiece, hcol, halfPiece]
    show ((1 - (t : ℝ)) * (2 * pointRadius hm p s.1) + t) • bentLine _ up (τ, s, t) =
      bentLine _ up (τ, s, t)
    rw [hr]
    norm_num

include hI hJs hM hlab in
/-- The curves of the standard configuration are the extremum. -/
theorem halfTangle_eq_cellExtremum :
    halfTangle hm B hB J hJ =
      cellExtremum (turnMember B hB) up (abs_turnMember_dir_le B hB) hk := by
  obtain ⟨p, hp, hu⟩ := exists_forall_eq_of_standard hM
  rw [← pointTangle_eq_cellExtremum hm B hB J hJ up hI hJs hlab hk p hp]
  refine (isUnion_halfTangle hm B hB J hJ).eq
    ⟨rfl, Set.ext fun x ↦ ?_, fun q _ t v hv hv' u ↦ ?_⟩
  · simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun h ↦ ⟨p, h⟩, fun ⟨q, hq⟩ ↦ hu q ▸ hq⟩
  · obtain rfl := hu q
    rfl

include hI hJs hM hlab in
/-- **The standard configuration is drawn as the marked extremum.** -/
theorem halfMember_eq_extremumMember (b : C(ExtSimplex l, Bool))
    (hb : ∀ s, b s = (up || sgn s)) :
    halfMember hm B hB J hJ sgn =
      extremumMember (turnMember B hB) up (abs_turnMember_dir_le B hB) hk b := by
  refine MarkedSimplex.ext_mark (halfTangle_eq_cellExtremum hm B hB J hJ up hI hJs hM hlab hk)
    fun q hq hq' ↦ ?_
  obtain ⟨p, hp⟩ := exists_owner hm B hB J hJ ⟨q, hq⟩
  obtain ⟨p₀, hp₀, hu⟩ := exists_forall_eq_of_standard hM
  obtain rfl := hu p
  refine (halfMark_eq hm B hB J hJ sgn ⟨q, hq⟩ hp).trans ?_
  have hcol : pointColour p = Sum.inr up := congrArg Prod.fst (hlab _)
  have hr : ∀ s : ExtSimplex l, pointRadius hm p s.1 = 1 / 2 := fun s ↦
    (pointRadius_apply hm p s).trans (congrArg Prod.snd (hlab _))
  have hc : ∀ s : ExtSimplex l, pointCentre p s.1 = 0 := fun s ↦
    (pointCentre_apply p s).trans (hp₀ s)
  have h0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin k → ℝ) 0 = (0 : Fin (k + 1) → ℝ) :=
    funext fun i ↦ by induction i using Fin.lastCases <;> simp
  show pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p) _ =
    (endCutoff _ (fun j ↦ q.1 (Sum.inr j)) q.2 * signOf (b q.2)) • _
  simp only [hcol, pieceMark, hc, hr, h0, hb]
  norm_num

end Standard

section Cell

open HigherCat (cellIndex)

variable {k : ℕ} {l : SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (cellIndex (k + 1) (k + 1) i.castSucc).len) l.len}
  (hm : HasMargins (K := fun i ↦ cellIndex (k + 1) (k + 1) i.castSucc) σ.I (toColouredSpread σ))
  (ψ : cellIndex (k + 1) (k + 1) (Fin.last k) ⟶ ⦋1⦌)
  (hψ : ∀ j, (ψ.toOrderHom j : ℕ) = j)
  (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l))
  (hI : ∀ i : Fin (k + 0),
    σ.I i = standardIntervals (cellIndex (k + 1) (k + 1) i.castSucc).len l.len)
  (hM : ∀ x, x ∈ σ.M ↔ x.2.1 = 0)

include hψ in
/-- The selection of all the time is the standard intervals. -/
theorem halfInterval_eq_standardIntervals :
    halfInterval l.len ψ =
      standardIntervals (cellIndex (k + 1) (k + 1) (Fin.last k)).len l.len :=
  IntSimplex.ext
    (funext fun j ↦ funext fun _ ↦ congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 3) (hψ j))
    (funext fun j ↦ funext fun _ ↦ congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 1) (hψ j))

include hψ hI hM in
/-- **A standard minimum in the cell is the member of the cell of minima.** -/
theorem shiftedMember_eq_minimum (hlab : ∀ q, σ.label q = (Sum.inr true, 1 / 2)) :
    shiftedMember hm ψ (SimplexCategory.const l ⦋1⦌ 0) u =
      (minimumFamily k).member (l := op l) ((forgetSign 0 k).app (op l) u) := by
  rw [shiftedMember_const_zero]
  exact halfMember_eq_extremumMember hm _ _ _ _ _ true hI
    (halfInterval_eq_standardIntervals ψ hψ) hM hlab cellLengths_eq _ fun _ ↦ rfl

include hψ hI hM in
/-- **A standard maximum in the cell is the member of the cell of maxima.** -/
theorem shiftedMember_eq_maximum (hlab : ∀ q, σ.label q = (Sum.inr false, 1 / 2)) :
    shiftedMember hm ψ (SimplexCategory.const l ⦋1⦌ 0) u =
      (maximumFamily k).member (l := op l) u := by
  rw [shiftedMember_const_zero]
  exact halfMember_eq_extremumMember hm _ _ _ _ _ false hI
    (halfInterval_eq_standardIntervals ψ hψ) hM hlab cellLengths_eq _
      fun _ ↦ (Bool.false_or _).symm

end Cell

end TangleGeneral.DimensionOne
