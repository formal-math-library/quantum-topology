import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.TopFrameWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFront

/-!
# Walls out at the front of the top axis

At the margins of the top axis the leg gives what straight starts ask, whatever the frames.  So the
frames of data at the top are straight starts there, and over intervals at the walls of natural
numbers above the bound of their ends their straight move is placed.

## Main definitions

* `TangleGeneral.Higher.topLegStarts`: the starts on the leg at the top.
* `TangleGeneral.Higher.topLegWalls`: the intervals of the frames.

## Main results

* `TangleGeneral.Higher.isStraightStart_topLeg`: **they are straight starts.**
* `TangleGeneral.Higher.isPlanePlaced_topLegWalls`: **the straight move is placed** over the walls.
-/

open CategoryTheory Simplicial Opposite Set Filter HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 2))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hp : (p : ℕ) = m + 1) {a₀ : ι} (hg : g a₀ = 1)
  {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))

variable
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {prof : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (hdata : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    IsTopFrameData ax g p ((squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB
      hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))).app L z)
      (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z) (D z) (prof z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    D ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      D z (ExtSimplex.map f.unop.toOrderHom s) ∧
    (∀ Y, prof ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) (Y, s.1) =
      prof z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
    μ ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hprof : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
    let last := birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T (Nat.le_add_left 1 m) last
      (hasBirthForm_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T _
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) fun _ ↦ 1) z
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)
    ∀ Y ∈ Ioo ((J (axisDir k (m + 1))).a 0 s) ((J (axisDir k (m + 1))).b (Fin.last _) s),
      Y ∈ foldSet σ s ∧ prof z (Y, s.1) = foldValue σ (Y, s))

include hdata hprof in
/-- **The frames of the data are straight starts** on the leg. -/
theorem isStraightStart_topLeg {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let flat := topLegFlat h hπ hB hBP hall hp hg hax
    let hflat := isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax
    let σ := LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T flat
        hflat)).app L z)
    IsStraightStart p ax σ (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T
      (Nat.le_add_left 1 m) _
        (hasBirthForm_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat
          fun _ ↦ 1) z)
      (birthLegCentre h (Nat.le_add_left 1 m) hπ hB hBP hall z)
      (topInflectionFrame ax g σ (D z) (prof z) (μ z)) := by
  intro flat hflat σ
  obtain ⟨hc, hbox, hrows, hfold⟩ :=
    start_fields_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat z
  exact (hdata z).isStraightStart hax
    (isFoldInflection_birthLegCentre h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat z)
      (hprof z) hc
    (hasAlongMargins_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat z)
      hbox hrows
    (hfold (hdata z).contDiff_profile
      (fun s ↦ let ⟨x₀, hx, _⟩ := (hdata z).inflected s.1; ⟨x₀, hx⟩)
      fun s Y hY ↦ (hprof z s Y hY).2)

include hdata hnat in
/-- **The starts on the leg**, natural. -/
def topLegStarts : StraightStarts (SimplexData.self (birthPart π p (IsPairClass g p) B
    IsStarMember d ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet) d a₀
    fun z ↦ topBirthSlopeAt ax (D z) g :=
  StraightStarts.ofTopFrameData
    (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))) hdata hnat
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T (Nat.le_add_left 1 m) _
      (hasBirthForm_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) fun _ ↦ 1))
    (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h hBP) T (Nat.le_add_left 1 m) _ _) hg

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    let S := topLegStarts h hπ hB hBP hall T hp hg hax hdata hnat
    (S.frame z).endReach (S.intervals z) s ≤ u.value z s)

/-- The intervals of the frames: the walls of the starts. -/
abbrev topLegWalls {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember
    d ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    ∀ a, IntSimplex (d.unop a).len L.unop.len :=
  (topLegStarts h hπ hB hBP hall T hp hg hax hdata hnat).wallsAt u v hax (Nat.le_add_left 1 m)
    (p := p) hp
    (fun _ ↦ 1) z

include hnat hprof hu in
/-- **Over them the straight move is placed** at all times. -/
theorem isPlanePlaced_topLegWalls {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let F := topInflectionFrame ax g (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))).app L z)) (D z) (prof z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w)
      (topLegWalls h hπ hB hBP hall T hp hg hax hdata hnat u v z) :=
  (topLegStarts h hπ hB hBP hall T hp hg hax hdata hnat).isPlanePlaced_wallsAt u v hax
    (Nat.le_add_left 1 m) hp
    (fun z ↦ isStraightStart_topLeg h hπ hB hBP hall T hp hg hax hdata hprof z) hu w z

end TangleGeneral.Higher

end
