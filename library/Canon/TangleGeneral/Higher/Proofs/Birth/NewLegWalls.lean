import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegChosen
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FrameWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.SqueezedFold

/-!
# Walls out on the new leg

After the contraction across the axis of the new leg the numbers of the leg give the margins, the
chords keep the boxes and the values along the fold are a straight fold over the squeezed
intervals.  So frames of data with these values as profiles are straight starts there, and over
the walls at natural numbers above the bound of their ends the squeeze reaches their straight
move through walls out.

## Main definitions

* `TangleGeneral.Higher.birthLegStarts`: the starts on the leg.

## Main results

* `TangleGeneral.Higher.hasAlongMargins_birthLegAcrossStage`, `start_fields_birthLegAcrossStage`:
  what the leg gives for starts of walls out.
* `TangleGeneral.Higher.isStraightStart_birthLeg`: **they are straight starts.**
* `TangleGeneral.Higher.isReached_straightStage_walls`: **the straight move is reached.**
-/

open CategoryTheory Simplicial Opposite Set Filter HigherBord HigherTangle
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
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

/-- **The numbers of the leg give margins** after contracting across. -/
theorem hasAlongMargins_birthLegAcrossStage
    (flat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
    (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
        IsUpperSet {Λ | flat.Allows z s Λ})
    {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) :
    HasAlongMargins p (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z))
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
        (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z)
      (birthLegCentre h hn hπ hB hBP hall z) s := by
  obtain ⟨τ, J₀, T₀, hν, -, -⟩ := exists_isShrunkAcross_squeezeAgainMap h hn hBP _ _ _ _ flat hflat
    (birthNarrowStage h hn hB hBP _ (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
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
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) fun _ _ ↦ rfl) z
  have hc := hasMemberCharts_of_hasBirthForm _ (hasBirthForm_squeezeAgainMap T
    (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z)
  let C := (nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn _
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z).some
  exact hν.hasAlongMargins s C hc (exists_descends_squeezeAgainMap h hn hB hBP hall _ z C hc)

/-- **The boxes of the leg for a start**: the centre is in the span, the chords at scale `0` keep
the boxes, the intervals before the axis stay and every smooth inflected profile with the values
along the fold over the span is a straight fold. -/
theorem start_fields_birthLegAcrossStage
    (flat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
    (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
        IsUpperSet {Λ | flat.Allows z s Λ})
    {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let σ := LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    let ζ := birthLegCentre h hn hπ hB hBP hall z
    (∀ s : ExtSimplex L.unop.len,
        ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)) ∧
      ChordKeepsBox σ J ζ (fun _ ↦ 0) ∧
      (∀ (s : ExtSimplex L.unop.len) a, a < axisDir k n →
        (J a).a 0 s ≤ (σ.I a).a 0 s ∧ (σ.I a).b (Fin.last _) s ≤ (J a).b (Fin.last _) s) ∧
      ∀ {f : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ f →
        (∀ s : ExtSimplex L.unop.len, ∃ x₀, IsInflectedProfile (fun Y ↦ f (Y, s.1)) x₀) →
        (∀ s : ExtSimplex L.unop.len,
          ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
            f (Y, s.1) = foldValue σ (Y, s)) →
        ∃ t₁ t₂, CobordismLow.Sites.IsStraightFold (lastTwoIntervals J)
          (fun z ↦ f (z.1, z.2.1)) t₁ t₂ := by
  intro σ J ζ
  obtain ⟨hroom, hcut⟩ := alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z
  refine ⟨hroom.centre, fun s Y hY ↦ ?_, fun s a ha ↦ ?_, fun hf hi he ↦ ⟨_, _,
    FoldStar.isStraightFold_squeezedEnd _ hn (hasMemberCharts_of_hasBirthForm _
      (hasBirthForm_squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
        (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z)) hf hi he⟩⟩
  · have := (hcut fun _ ↦ 1).2 s Y hY
    rw [chordPoint, alongScale_one] at this
    exact this
  · rw [show J a = σ.I a from foldIntervals_of_ne _ _ _ ha.ne (ha.trans_le (Fin.le_last _)).ne]
    exact ⟨le_rfl, le_rfl⟩

variable {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
  (hi : (p : ℕ) + 1 ≤ n)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k n}
  {prof : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (hdata : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    IsFrameData ax hi g p ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))).app L z)
      (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) z) (D z) (prof z) (μ z))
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
    let last := birthLegAcrossStage h hn hπ hB hBP hall T
      (birthLegFlat h hn hπ hB hBP hall hg hax hi)
      (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T _
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) fun _ ↦ 1) z
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)
    ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      Y ∈ foldSet σ s ∧ prof z (Y, s.1) = foldValue σ (Y, s))


include hdata hprof in
/-- **The frames of the data are straight starts** on the leg. -/
theorem isStraightStart_birthLeg {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let σ := LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
    IsStraightStart p ax σ (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
        (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z)
      (birthLegCentre h hn hπ hB hBP hall z)
      (inflectionFrame ax hi g σ (D z) (prof z) (μ z)) := by
  intro flat hflat σ
  obtain ⟨hc, hbox, hrows, hfold⟩ :=
    start_fields_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z
  exact (hdata z).isStraightStart hn hax
    (isFoldInflection_birthLegCentre h hn hπ hB hBP hall T flat hflat z) (hprof z) hc
    (hasAlongMargins_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z) hbox hrows
    (hfold (hdata z).contDiff_profile
      (fun s ↦ let ⟨x₀, hx, _⟩ := (hdata z).inflected s.1; ⟨x₀, hx⟩)
      fun s Y hY ↦ (hprof z s Y hY).2)

include hdata hnat in
/-- **The starts on the leg**, natural. -/
def birthLegStarts : StraightStarts (SimplexData.self (birthPart π p (IsPairClass g p) B
    IsStarMember d ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet) d a₀
    fun z ↦ birthSlopeAt ax hi (D z) g :=
  StraightStarts.ofFrameData
    (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
      (birthLegFlat h hn hπ hB hBP hall hg hax hi)
      (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))) hdata hnat
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) fun _ ↦ 1))
    (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h hBP) T hn _ _) hn hg

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
    (S.frame z).endReach (S.intervals z) s ≤ u.value z s)

/-- The intervals of the frames: the walls of the starts. -/
abbrev birthLegWalls {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember
    d ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    ∀ a, IntSimplex (d.unop a).len L.unop.len :=
  (birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).wallsAt u v hax hn (p := p) rfl
    (fun _ ↦ 1) z

include hnat hprof in
/-- They are natural. -/
theorem birthLegWalls_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat u v
        ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ (birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat u v z a).spatial
        f.unop.toOrderHom :=
  (birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).wallsAt_map u v hax hn rfl
    (fun z ↦ isStraightStart_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hprof z) f
    (fun _ ↦ 1) z

include hnat hprof hu in
/-- **Over them the straight move is placed** at all times. -/
theorem isPlanePlaced_birthLegWalls {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let F := inflectionFrame ax hi g (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))).app L z)) (D z) (prof z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w)
      (birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat u v z) :=
  (birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).isPlanePlaced_wallsAt u v hax hn rfl
    (fun z ↦ isStraightStart_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hprof z) hu w z

include hprof hu in
/-- **Through walls out the squeeze reaches the straight move**, when the graphs of the straight
move and of walls out stay in the part. -/
theorem isReached_straightStage_walls
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      frameGraph ((hdata z).isStraightFrame hn)
        (isPlanePlaced_birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v hu w z)
        (markTwistAction k n)
        (markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
            (birthLegFlat h hn hπ hB hBP hall hg hax hi)
            (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)))
          (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
            (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)) z)
        (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
        (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
        ((hdata z).isSource hn hax) ∈
        (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d).obj L) :
    let C := FrameChoice.ofFrameData T
      (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))) hn
      (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))
      (fun f z s ↦ birthLegMark_map h hn hπ hB hBP hall
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) f z s)
      (birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat u v)
      (birthLegWalls_map h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v)
      (markTwistAction k n) hdata hnat hax
      (isPlanePlaced_birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v hu) hmem
    (∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : T.Data L)
      (hJ : IsPlanePlaced (C.frame E).centre (C.frame E).plane
        ((C.frame E).timedHeight ax fun _ ↦ 0)
        ((birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).wallsAt u v hax hn
          (p := p) rfl w (T.toSimplex E))),
      frameGraph (C.isStraightFrame E) hJ C.action (C.source E) (C.point E) (C.point_mem E)
        (C.isSource E) ∈
        (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d).obj L) →
      SimplexData.Stage.IsReached
        (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB hn
          (isGoodOffHorizontal_classCondition _ _) hBP h T)
        C.straightStage := by
  intro C hmove
  let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
  have hS := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hprof z
  exact isReached_straightStage_chosen h hn hπ hB hBP hall T hg hax hi _ _ hdata hnat _ hmem hprof
    (C.startWalls S u v hax hn (p := p) rfl hS (fun _ ↦ rfl) hmove)
    (fun E ↦ C.startWalls_zero S u v hax hn rfl hS (fun _ ↦ rfl) hmove E)
    fun E ↦ C.startWalls_one S u v hax hn rfl hS (fun _ ↦ rfl) hmove (fun _ ↦ rfl) E

end TangleGeneral.Higher

end
