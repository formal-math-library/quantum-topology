import Canon.TangleGeneral.Higher.Proofs.Birth.MarkFront
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegMove

/-!
# The straight graphs at the start of the new leg

After the contraction along the axis about the inflection and the move of the marks, the families
of the new leg are in the new part at the births.  So a straight frame which starts at the end of
this contraction, with the moved marks at the points of the inflections, has its graph at the time
zero over the intervals of the contraction there.

## Main results

* `TangleGeneral.Higher.frameGraph_birthLegMark_mem`: **the straight graphs at the start are in
  the new part at the births.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})
  (hle : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s Λ,
      flat.Allows z s Λ → (birthAxisMargins h hn hπ hB hBP hall).Allows z s Λ ∧
        (birthMarkMargins h hn hπ hB hBP hall).Allows z s Λ)
  {i : ℕ} {ι' : Type} [Fintype ι'] {L : SimplexCategoryᵒᵖ}
  {R : (Fin (L.unop.len + 1) → ℝ) → ι' → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} (hF : IsStraightFrame R F) {ax : Fin (k + n)}
  (hax : (ax : ℕ) + 1 = k + n)
  (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
  (he : IsAlongEnd p (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z))
    (birthLegCentre h hn hπ hB hBP hall z) F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z))

include hB hall hle hax he in
/-- **The straight graphs at the start are in the new part at the births**, with the moved marks at
the points of the inflections. -/
theorem frameGraph_birthLegMark_mem
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    (hI : J = acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ s, o s ∈ fibre (moveSource (birthLegMark h hn hπ hB hBP hall flat hflat z) (fun _ ↦ 1)
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)).M s)
    (hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane (F.plane s.1) ax
      (pathStart (markProj π (Mark k n))
        ((moveSource (birthLegMark h hn hπ hB hBP hall flat hflat z) (fun _ ↦ 1)
          ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L
            z)).label ⟨(o s, s), ho s⟩)))
    (hpoint : ∀ s : ExtSimplex L.unop.len, o s = euclid 0 _ ((0 : Fin 0 → ℝ),
      foldPoint (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z))
        (birthLegCentre h hn hπ hB hBP hall z s.1, s))) :
    frameGraph hF hJ (markTwistAction k n)
        (moveSource (birthLegMark h hn hπ hB hBP hall flat hflat z) (fun _ ↦ 1)
          ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z))
        o ho hU ∈
      (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d).obj L := by
  have hk : k + n - 1 < k + n := Nat.sub_lt (by omega) one_pos
  obtain rfl : ax = (⟨k + n - 1, hk⟩ : Fin (k + n)) := Fin.ext (by simp; omega)
  subst hI
  have hmem := movedImage_birthSubpart_mem h hn hB hBP hall (markTwistAction k n)
    (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1)
    (birthLegCentre h hn hπ hB hBP hall)
    (fun z ↦ contDiff_legInflection
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
    (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).2)
    (birthLegMark h hn hπ hB hBP hall flat hflat)
    (hasBirthFormNear_birthLegMovedImage h hn hπ hB hBP hall T flat hflat hle) (fun _ ↦ 1) z
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) hmem
  exact alongLabelled_eq_planeGraphLabelled hn
    (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1.centre
    (markTwistAction k n)
    (ρ := moveSource (birthLegMark h hn hπ hB hBP hall flat hflat z) (fun _ ↦ 1)
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)) he
    _ _ _ _ _ _ _ _ (fun s ↦ alongScale_one s) (hU := fun q ↦ hU q.1.2) hpoint

end TangleGeneral.Higher

end
