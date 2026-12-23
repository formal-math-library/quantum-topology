import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLeg
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongShrunk
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach

/-!
# The room and the cuts of the contraction along the axis in the chain of the new leg

In the chain of the new leg the narrowed tangles are parts of the shrunk families with rows in the
narrowed intervals.  After contracting across the axis they are those at scale `0`, and as the new
middle descends the inflection of the leg lies in their spans squeezed again.  There the numbers
of the leg give the room, the cuts and the chords to contract along the axis about it.

## Main results

* `TangleGeneral.Higher.isShrunkPart_birthNarrowStage`: the narrowed tangles.
* `TangleGeneral.Higher.exists_isShrunkAcross_squeezeAgainMap`: those contracted across.
* `TangleGeneral.Higher.alongRoom_cuts_squeezeAgainMap`: **the room, the cuts and the chords.**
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

section Generic

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {T : SimplexData (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet}
  -- the families of the leg
  (r : (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
    SSet.Subcomplex _).toSSet ⟶ (markedTangles π (Mark k n)).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
      ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
        deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

section Across

variable
  -- the tangles before contracting across
  (last : T.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z))
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    MissesVertical p ((squeezeAgainMap T last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    acrossImage (squeezeAgainMap T last) hn
        (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform)
        (isAcrossRoom_acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform)
        hcut hmiss w z ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
  (hshrunk : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      IsShrunkPart r hfold hn hcharts hdown flat hflat (markTwistAction k n) z
        (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)))

include hshrunk in
/-- **After contracting across the tangles are parts of the shrunk families at the scale `0`.** -/
theorem exists_isShrunkAcross_squeezeAgainMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    ∃ τ J₀ T₀, IsShrunkAcross r hfold hn hcharts hdown flat hflat (markTwistAction k n) z τ
        (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T (acrossAgainStage
          (isBirthSubpart_inf_newPart h hBP) T hn last hform hcut hmiss hmem)).app L z)) J₀ T₀ ∧
      HasMemberCharts τ p ∧
      boxFamily (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T (acrossAgainStage
          (isBirthSubpart_inf_newPart h hBP) T hn last hform hcut hmiss hmem)).app L z)).I ⊆
        boxFamily J₀ := by
  let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z
  rw [squeezeAgainMap_acrossAgainStage (isBirthSubpart_inf_newPart h hBP) T hn last hform hcut
    hmiss hmem z]
  refine ⟨_, J, acrossScale fun _ ↦ 1,
    { toIsShrunkPart := hshrunk z
      scaled := rfl
      scale_eq := acrossScale_one
      within_rows := fun i hi j s ↦ ?_
      within_window := fun s ↦ ?_ },
    hasMemberCharts_of_hasBirthForm _ (hasBirthForm_squeezeAgainMap T last hform z),
    boxFamily_innerRamp_subset J fun _ ↦ 1⟩
  · have e : J i = (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)).I i :=
      foldIntervals_of_ne _ _ _ hi.ne (hi.trans_le (Fin.le_last _)).ne
    obtain ⟨h₁, h₂⟩ := innerRamp_mem J (fun _ ↦ 1) i j s
    rw [e] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · let C := (nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn last
      hform z).some
    obtain ⟨c, e₁, -⟩ := C.exists_level_squeezed hn (fun _ ↦ 1) 0 s
    obtain ⟨c', -, e₂⟩ := C.exists_level_squeezed hn (fun _ ↦ 1) (Fin.last _) s
    exact ⟨((((squeezeAgainMap T last).app L z).I _).a_mono 0 c (Fin.zero_le _) s).trans
        (e₁.trans (innerRamp_mem J (fun _ ↦ 1) _ 0 s).1),
      ((innerRamp_mem J (fun _ ↦ 1) _ _ s).2.trans e₂).trans
        ((((squeezeAgainMap T last).app L z).I _).b_mono c' _ (Fin.le_last _) s)⟩

end Across

section Along

variable
  -- the tangles after contracting across
  (last : T.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (hacross : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      ∃ τ J₀ T₀, IsShrunkAcross r hfold hn hcharts hdown flat hflat (markTwistAction k n) z τ
          (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)) J₀ T₀ ∧
        HasMemberCharts τ p ∧
        boxFamily (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)).I ⊆
          boxFamily J₀)

include hn hB hBP hall in
/-- The families squeezed again descend. -/
theorem exists_descends_squeezeAgainMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)))
    (hc : HasMemberCharts (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)) p)
    (s : ExtSimplex L.unop.len) :
    ∃ Y ∈ foldSet (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)) s,
      deriv (fun W ↦ foldValue
        (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)) (W, s)) Y < 0 := by
  have hz : (squeezeAgainMap T last).app L z ∈ (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d).obj L := by
    rw [← T.toSimplex_choose z, squeezeAgainMap, trimmedInnerMap_app]
    exact (isBirthSubpart_inf_newPart h hBP).innerCut_mem hB hn _ _
  exact (new_middle_iff ((squeezeAgainMap T last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) hn hc
      (hall _ hz.1.1.2) (C.isStarAt hn hc)).1
    ((mem_newPart_iff_new_middle h hBP hz.1).1 hz.2) s

include hB hall hacross in
/-- **The room and the cuts of the contraction along the axis**, and the chords. -/
theorem alongRoom_cuts_squeezeAgainMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z
    let ζ := pointValue ((legInflection r hfold hn hcharts hdown).value z)
    IsAlongRoom p σ J ζ ∧
      ∀ w, AlongCuts p σ J ζ (alongScale w) ∧ ChordKeepsBox σ J ζ (alongScale w) := by
  intro σ J ζ
  obtain ⟨τ, J₀, T₀, hν, hτ, hbox⟩ := hacross z
  have hc : HasMemberCharts σ p :=
    hasMemberCharts_of_hasBirthForm _ (hasBirthForm_squeezeAgainMap T last hform z)
  let C := (nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn last
    hform z).some
  have hd := exists_descends_squeezeAgainMap h hn hB hBP hall last z C hc
  have hroom : IsAlongRoom p σ J ζ := isAlongRoom_acrossSet hn hτ hν.scale_eq hν.scaled hbox
    (boxFamily_foldIntervals_subset C.toProfile C.isSmooth _ hn)
    (fun s _ hX ↦ C.mem_foldSet
      (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (Ioo_subset_Icc_self hX)).1)
    fun s ↦ by
      dsimp only [ζ]
      rw [pointValue_val]
      exact hν.inflection_mem_span s C hc (hd s)
  exact ⟨hroom, fun w ↦ ⟨hν.alongCuts C hc hd (contDiff_alongScale w).1
      fun s ↦ ⟨(alongScale_mem w s).1.1, (alongScale_mem w s).1.2⟩,
    hν.chordKeepsBox C (fun s ↦ ⟨(alongScale_mem w s).1.1, (alongScale_mem w s).1.2⟩) hroom⟩⟩

end Along

end Generic

section Chain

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
  (C : NarrowChoice (stageEnd T (birthHalveStage h hn hπ hB hBP hall T flat hflat)) p)
  (hcentre : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L), C.centre z =
      legCentre (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)
        (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
  (hrate : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s, C.rate z s =
      (legRate (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)).value z s)

include hcentre hrate in
/-- **In the chain of the new leg** the narrowed tangles are parts of the shrunk families, as
contracting along the axis asks. -/
theorem isShrunkPart_birthNarrowStage {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    IsShrunkPart (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat (markTwistAction k n) z
      (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T
        (birthNarrowStage h hn hB hBP _
          (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C)).app L z)) := by
  rw [squeezeAgainMap_birthNarrowStage h hn hπ hB hBP hall T flat hflat C z]
  obtain ⟨hM, hbox, hrows⟩ := mem_birthHalveStage_iff h hn hπ hB hBP hall T flat hflat z
  obtain ⟨h₁, h₂, h₃⟩ := narrowed_part _ _ hn _ _ flat hflat (markTwistAction k n) z hM hbox hrows
    (C.isNarrowing_rateAt (fun _ ↦ 1) z) (C.isSmooth_centre z)
    (C.isSmooth_rateAt (fun _ ↦ 1) z) (hcentre z)
    (fun s ↦ by simp [NarrowChoice.rateAt, hrate z s, Generation.vertexRamp_one])
  exact ⟨h₁, h₂, h₃⟩

end Chain

end TangleGeneral.Higher

end
