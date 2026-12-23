import Canon.TangleGeneral.Higher.Proofs.Birth.MarkStraight
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegInflection
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegStraight

/-!
# The new leg from the squeeze to the straight move

After the contraction along the axis about the inflection the marks at the centres move to given
natural marks.  Where frames of straight moves take their labels from there and a move of their
intervals starts at those of the contraction, the new leg goes on through walls out and the
straight move.  So the squeeze reaches the straight move.

## Main definitions

* `TangleGeneral.Higher.birthLegMarkStage`: moving the marks at the inflection.

## Main results

* `TangleGeneral.Higher.isReached_birthLegMarkStage`: it is reached from the squeeze.
* `TangleGeneral.Higher.isReached_straightStage_birthLeg`: **so is the straight move.**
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
      flat.Allows z s Λ → (birthAxisMargins h hn hπ hB hBP hall).Allows z s Λ)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    b ((birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      b z (ExtSimplex.map f.unop.toOrderHom s))
  (hmoved : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
    HasBirthFormNear p (IsPairClass g j) (simplexMembers (movedImage
      (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat))
      (markTwistAction k n) hn
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
        (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1))
      (birthLegCentre h hn hπ hB hBP hall)
      (fun z ↦ contDiff_legInflection
        (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)
        (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
      (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1)
      (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).1)
      b w z) s))

include hb in
/-- **Moving the marks at the inflection.** -/
def birthLegMarkStage : T.Stage :=
  birthMarkStage h hn hB hBP hall (markTwistAction k n)
    (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1)
    (birthLegCentre h hn hπ hB hBP hall)
    (fun z ↦ contDiff_legInflection
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
    (fun f z s ↦ legInflection_pushforward
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) f z s)
    (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).2)
    b hb hmoved

include hle in
/-- **It is reached from the squeeze.** -/
theorem isReached_birthLegMarkStage :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g j) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      (birthLegMarkStage h hn hπ hB hBP hall T flat hflat b hb hmoved) :=
  isReached_birthMarkStage h hn hB hBP hall (markTwistAction k n) _
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1)
    (birthLegCentre h hn hπ hB hBP hall) _
    (fun f z s ↦ legInflection_pushforward
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) f z s)
    (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).2)
    b hb (hasBirthFormNear_birthLegAlongImage h hn hπ hB hBP hall T flat hflat hle) hmoved
    (isReached_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)

variable {i : ℕ} {ι' : Type} [Fintype ι'] {ax : Fin (k + n)}
  {R : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → ι' →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice T ax R)
  (hact : C.action = markTwistAction k n) (hax : (ax : ℕ) + 1 = k + n)
  (hsource : ∀ {L} (D : T.Data L), C.source D = moveSource (b (T.toSimplex D)) (fun _ ↦ 1)
    ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L
      (T.toSimplex D)))
  (he : ∀ {L} (D : T.Data L), IsAlongEnd p (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L
        (T.toSimplex D)))
    (birthLegCentre h hn hπ hB hBP hall (T.toSimplex D)) (C.frame D).centre (C.frame D).plane
    ((C.frame D).timedHeight ax fun _ ↦ 0)
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1)
      (T.toSimplex D)))
  (hpoint : ∀ {L} (D : T.Data L) (s : ExtSimplex L.unop.len), C.point D s =
    euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L
        (T.toSimplex D))) (birthLegCentre h hn hπ hB hBP hall (T.toSimplex D) s.1, s)))
  (M : IntervalMove C.toGraphChoice)
  (hI₀ : ∀ {L} (D : T.Data L), M.intervals (fun _ ↦ 0) D =
    acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1)
      (T.toSimplex D))
  (hI₁ : ∀ {L} (D : T.Data L), M.intervals (fun _ ↦ 1) D = C.intervals D)

include hle hb hmoved hact hax hsource he hpoint hI₀ hI₁ in
/-- **The squeeze reaches the straight move.** -/
theorem isReached_straightStage_birthLeg :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g j) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      C.straightStage := by
  refine SimplexData.Stage.IsReached.straightMove
    (isReached_birthLegMarkStage h hn hπ hB hBP hall T flat hflat hle b hb hmoved) C M
    (fun L D ↦ ?_) hI₁
  have key : ∀ (α : TwistAction k (n + 1) (Mark k n)), α = C.action → ∀ hmem,
      T.toSimplex ((markStage T
        (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)) α hn
        (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
          (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1))
        (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h hBP) T hn _
          (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1))
        (birthLegCentre h hn hπ hB hBP hall)
        (fun z ↦ contDiff_legInflection
          (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
          (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
          (hasMemberCharts_birthNewMap h hn hπ _ hB _)
          (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
        (fun f z s ↦ legInflection_pushforward
          (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
          (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
          (hasMemberCharts_birthNewMap h hn hπ _ hB _)
          (descends_birthNewMap h hn hBP hπ _ hB _ hall) f z s)
        (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1)
        (fun w z ↦
          ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).2 w).1)
        b hb hmem).deform (fun _ ↦ 1) D) =
      T.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 0) D) := by
    rintro α rfl hmem
    exact C.toSimplex_markStage_one_eq_move hax _ hn _ _ _ _ _ _ _ b hb hmem hsource he hpoint M
      hI₀ L D
  exact key (markTwistAction k n) hact.symm fun w z ↦ movedImage_birthSubpart_mem h hn hB hBP hall
    (markTwistAction k n) (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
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
    b hmoved w z

end TangleGeneral.Higher

end
