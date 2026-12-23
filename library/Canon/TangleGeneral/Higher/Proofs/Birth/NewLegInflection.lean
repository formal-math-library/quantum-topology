import Canon.TangleGeneral.Higher.Proofs.Birth.AlongLeg
import Canon.TangleGeneral.Higher.Proofs.Birth.AxisBoundKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegAlong
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegFront

/-!
# The new leg up to the contraction along the axis about the inflection

At the choice of the leg the inflection of the leg has room, cuts and chords to contract along the
axis about it after the contraction across the axis.  Where the margins of flattening allow those of
the axes, the contracted families have the form.

## Main definitions

* `TangleGeneral.Higher.birthLegCentre`: the inflection as the centre.

## Main results

* `TangleGeneral.Higher.alongRoom_cuts_birthLegAcrossStage`: **room, cuts and chords.**
* `TangleGeneral.Higher.hasBirthFormNear_birthLegAlongImage`: **the contracted families have the
  form.**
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

/-- **The inflection of the leg**, at all vectors, as the centre along the axis. -/
abbrev birthLegCentre {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  pointValue ((legInflection
    (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _)
    (descends_birthNewMap h hn hBP hπ _ hB _ hall)).value z)

/-- **Room, cuts and chords to contract along the axis about the inflection** after the contraction
across it. -/
theorem alongRoom_cuts_birthLegAcrossStage {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let last := birthLegAcrossStage h hn hπ hB hBP hall T flat hflat
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    IsAlongRoom p σ J (birthLegCentre h hn hπ hB hBP hall z) ∧
      ∀ w, AlongCuts p σ J (birthLegCentre h hn hπ hB hBP hall z) (alongScale w) ∧
        ChordKeepsBox σ J (birthLegCentre h hn hπ hB hBP hall z) (alongScale w) :=
  alongRoom_cuts_squeezeAgainMap h hn hB hBP hall _ _ _ _ flat hflat _ _
    (fun z ↦ exists_isShrunkAcross_squeezeAgainMap h hn hBP _ _ _ _ flat hflat
      (birthNarrowStage h hn hB hBP _
        (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
        (birthLegChoice h hn hπ hB hBP hall T flat hflat))
      (hasBirthForm_birthNarrowStage h hn hB hBP _
        (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
        (birthLegChoice h hn hπ hB hBP hall T flat hflat))
      (fun w z ↦ hasAcrossCuts_birthNarrowStage h hn hπ hB hBP hall T flat hflat
        (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
      (fun w z ↦ missesVertical_birthNarrowStage h hn hπ hB hBP hall T flat hflat
        (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
      (fun w z ↦ acrossImage_birthSubpart_mem h hn hπ hB hBP hall _ _ _ _ w z)
      (isShrunkPart_birthNarrowStage h hn hπ hB hBP hall T flat hflat
        (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) fun _ _ ↦ rfl) z) z

variable
  (hle : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s Λ,
      flat.Allows z s Λ → (birthAxisMargins h hn hπ hB hBP hall).Allows z s Λ)

include hle in
/-- **The contracted families have the form.** -/
theorem hasBirthFormNear_birthLegAlongImage {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) :
    HasBirthFormNear p (IsPairClass g j) (simplexMembers (alongImage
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
      w z) s) :=
  hasBirthFormNear_alongImage_birthAcrossStage h hn hπ hB hBP hall T _
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
    (birthLegChoice h hn hπ hB hBP hall T flat hflat)
    (fun w z ↦ hasAcrossCuts_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (fun w z ↦ missesVertical_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    _ _ _ _ _
    (hasAxisBound_birthHalveStage h hn hπ hB hBP hall T flat hflat hle) w z s

end TangleGeneral.Higher

end
