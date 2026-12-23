import Canon.TangleGeneral.Higher.Proofs.Birth.LegInduction
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkShrink
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegInflection

/-!
# The marks at the front of the new leg

The bound along the axis and the bound on the way to the carried marks both pass from the shrunk
families through the front of the new leg, so after contracting along the axis about the inflection
moving the marks to the carried ones keeps the form of a birth.

## Main definitions

* `TangleGeneral.Higher.birthLegMark`: the carried marks of the new leg.
* `TangleGeneral.Higher.birthMarkMargins`: the margins of the magnification to move them.

## Main results

* `TangleGeneral.Higher.birthLegMark_map`: they are natural.
* `TangleGeneral.Higher.hasBirthFormNear_birthLegMovedImage`: **moving the marks after contracting
  along the axis about the inflection keeps the form.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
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

/-- The margins of the magnification to move the marks of the new leg. -/
def birthMarkMargins : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ :=
  legMarkMargins (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (isOpenCondition_isPairClass g j) (exists_memberChart_birthNewMap h hn hπ hB)

/-- The carried marks of the new leg. -/
def birthLegMark {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    C(ExtSimplex L.unop.len, Mark k n) :=
  legMark (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (exists_memberChart_birthNewMap h hn hπ hB) flat hflat z

/-- They are natural. -/
theorem birthLegMark_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len) :
    birthLegMark h hn hπ hB hBP hall flat hflat ((birthPart π p (IsPairClass g j) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      birthLegMark h hn hπ hB hBP hall flat hflat z (ExtSimplex.map f.unop.toOrderHom s) :=
  legMark_map (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (exists_memberChart_birthNewMap h hn hπ hB) flat hflat f z s

variable
  (hle : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s Λ,
      flat.Allows z s Λ → (birthAxisMargins h hn hπ hB hBP hall).Allows z s Λ ∧
        (birthMarkMargins h hn hπ hB hBP hall).Allows z s Λ)

include hle in
/-- **Moving the marks after contracting along the axis about the inflection keeps the form of a
birth.** -/
theorem hasBirthFormNear_birthLegMovedImage {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) :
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
      (birthLegMark h hn hπ hB hBP hall flat hflat) w z) s) := by
  have hroom := (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1
  have hc := hasMemberCharts_of_hasBirthForm _
    (hasBirthForm_squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
      (fun D t ↦ hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat _ D t) z)
  have hmem : ∀ t : ExtSimplex L.unop.len, birthLegCentre h hn hπ hB hBP hall z t.1 ∈
      foldSet (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)) t :=
      by
    intro t
    obtain ⟨dom, φ, F, sh, hch, hdom, -⟩ := hroom.exists_chart t
    exact (mem_foldSet_iff hn hch).2 (hdom _ (hroom.centre t))
  obtain ⟨haxis, hway⟩ := squeezeAgainMap_birthLegAcrossStage_induction h hn hπ hB hBP hall T flat
    hflat z (M := fun σ ↦
      HasAxisBound p (IsPairClass g j) σ s ((birthAxisBound h hn hπ hB hBP hall).value z s) ∧
        HasSegmentValues p (IsPairClass g j) σ s (birthLegCentre h hn hπ hB hBP hall z s.1)
          (birthLegMark h hn hπ hB hBP hall flat hflat z s)
          ((birthAxisBound h hn hπ hB hBP hall).value z s))
    (fun σ hσ J hJ hcut ↦ ⟨hσ.1.cutDown J hJ hcut, hσ.2.cutDown J hJ hcut⟩)
    (fun σ hσ J hr S hS hS01 hcut hmiss ↦ ⟨hσ.1.acrossFamily hn hr hS hS01 hcut hmiss,
      hσ.2.acrossFamily hn hr hS hS01 hcut hmiss⟩)
    ⟨hasAxisBound_shrinkImage _ _ hn _ _ (exists_memberChart_birthNewMap h hn hπ hB) flat hflat
        (fun _ z t Λ hΛ ↦ (hle z t Λ hΛ).1) z s, by
      rw [birthLegCentre, pointValue_val]
      exact hasSegmentValues_shrinkImage _ _ hn _ _ (exists_memberChart_birthNewMap h hn hπ hB)
        flat hflat (fun _ z t Λ hΛ ↦ (hle z t Λ hΛ).2) z s⟩
  exact hasBirthFormNear_movedImage_of_hasSegmentValues _ hn _ _ _ _ _
    (birthLegMark h hn hπ hB hBP hall flat hflat) hπ w z hc hmem haxis hway

end TangleGeneral.Higher

end
