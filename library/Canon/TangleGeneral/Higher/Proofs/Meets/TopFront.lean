import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegChosen
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomFollow
import Canon.TangleGeneral.Higher.Proofs.Birth.TopLegFrame
import Canon.TangleGeneral.Higher.Proofs.Meets.TopInstance

/-!
# The front of the middle leg at the top axis

A meet of slope classes with the identity lies in the next step, so the new leg of the births
applies to the new middle of its part at the births.  At the top axis its further margins are those
of the leg with the straight move at the frames of top births.  With the carried marks it runs from
the squeeze through the contractions and the straight move of frames of data at the inflections,
and on through zooms of the straight graphs which normalise them and scale their weights.

## Main definitions

* `TangleGeneral.Higher.topLegFlat`: **the further margins of the leg.**

## Main results

* `TangleGeneral.Higher.topLegFlat_spec`: the margins allow what the axes and the marks ask.
* `TangleGeneral.Higher.isReached_straightStage_topChosen`: **the straight move is reached.**
* `TangleGeneral.Higher.isReached_topFront`: **so are the zoomed straight graphs.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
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

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

variable (hone : ∃ i : s, g i = 1)

end TangleGeneral.Higher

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

/-- **The further margins of the leg at the top axis**: those of the contraction along the axis, of
moving the marks and of the straight move at the frames of the top births. -/
def topLegFlat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ :=
  legFlat (birthNewMap h (Nat.le_add_left 1 m) hπ (isOpenCondition_isPairClass g p) hB
      (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _) (Nat.le_add_left 1 m)
    (hasMemberCharts_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _)
    (descends_birthNewMap h (Nat.le_add_left 1 m) hBP hπ _ hB _ hall)
    (isOpenCondition_isPairClass g p) (exists_memberChart_birthNewMap h (Nat.le_add_left 1 m) hπ hB)
    (topLegStraightMargins
      (birthNewMap h (Nat.le_add_left 1 m) hπ (isOpenCondition_isPairClass g p) hB
        (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _) (Nat.le_add_left 1 m)
      (hasMemberCharts_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _)
      (descends_birthNewMap h (Nat.le_add_left 1 m) hBP hπ _ hB _ hall)
      (exists_memberChart_birthNewMap h (Nat.le_add_left 1 m) hπ hB) hp hg hax)
    (isUpperSet_topLegStraightMargins
      (birthNewMap h (Nat.le_add_left 1 m) hπ (isOpenCondition_isPairClass g p) hB
        (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _) (Nat.le_add_left 1 m)
      (hasMemberCharts_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _)
      (descends_birthNewMap h (Nat.le_add_left 1 m) hBP hπ _ hB _ hall)
      (exists_memberChart_birthNewMap h (Nat.le_add_left 1 m) hπ hB) hp hg hax)

/-- They are closed upwards. -/
theorem isUpperSet_topLegFlat ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (t : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (topLegFlat h hπ hB hBP hall hp hg hax).Allows z t Λ} :=
  isUpperSet_legFlat
      (birthNewMap h (Nat.le_add_left 1 m) hπ (isOpenCondition_isPairClass g p) hB
        (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _) (Nat.le_add_left 1 m)
      (hasMemberCharts_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _)
      (descends_birthNewMap h (Nat.le_add_left 1 m) hBP hπ _ hB _ hall)
      (isOpenCondition_isPairClass g p)
      (exists_memberChart_birthNewMap h (Nat.le_add_left 1 m) hπ hB)
      _ _ z t

/-- **They allow the margins of the axes and those of moving the marks.** -/
theorem topLegFlat_spec ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (t : ExtSimplex L.unop.len)
    (Λ : ℝ) (hΛ : (topLegFlat h hπ hB hBP hall hp hg hax).Allows z t Λ) :
    (birthAxisMargins h (Nat.le_add_left 1 m) hπ hB hBP hall).Allows z t Λ ∧
      (birthMarkMargins h (Nat.le_add_left 1 m) hπ hB hBP hall).Allows z t Λ :=
  hΛ.1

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
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    I ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ (I z a).spatial f.unop.toOrderHom)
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
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    let F := topInflectionFrame ax g (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))).app L z)) (D z) (prof z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    frameGraph (hdata z).isStraightFrame (hplaced w z) (markTwistAction k (m + 1))
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
          (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
        (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)) z)
      (inflectionSource (Nat.le_add_left 1 m) (hdata z).hasMemberCharts (hdata z).exists_inflection)
      (inflectionSource_mem (Nat.le_add_left 1 m) (hdata z).hasMemberCharts
        (hdata z).exists_inflection)
      ((hdata z).isSource hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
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

include hI hnat hprof in
/-- **At the top axis the squeeze reaches the straight move of the chosen frames**, through a
move of their intervals from those of the contraction along the axis. -/
theorem isReached_straightStage_topChosen :
    let C := FrameChoice.ofTopFrameData T
      (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
      (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))
      (fun f z s ↦ birthLegMark_map h (Nat.le_add_left 1 m) hπ hB hBP hall
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) f z s)
      I hI (markTwistAction k (m + 1)) hdata hnat hax hplaced hmem
    ∀ M : IntervalMove C.toGraphChoice,
      (∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 0) E =
        acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T (Nat.le_add_left 1 m) _
          (hasBirthForm_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
            (topLegFlat h hπ hB hBP hall hp hg hax)
            (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) fun _ ↦ 1) (T.toSimplex E)) →
      (∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 1) E = C.intervals E) →
      SimplexData.Stage.IsReached
        (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB (Nat.le_add_left 1 m)
          (isGoodOffHorizontal_classCondition _ _) hBP h T)
        C.straightStage := by
  intro C M hI₀ hI₁
  have hjoin := fun {L : SimplexCategoryᵒᵖ} (E : T.Data L) ↦
    FrameChoice.ofTopFrameData_join T _ _
      (fun f z s ↦ birthLegMark_map h (Nat.le_add_left 1 m) hπ hB hBP hall
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) f z s) I hI
      (markTwistAction k (m + 1)) hdata hnat hax hplaced hmem E
      (fun s ↦ isFoldInflection_birthLegCentre h (Nat.le_add_left 1 m) hπ hB hBP hall T _
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E) s)
      (hprof (T.toSimplex E))
  exact isReached_straightStage_birthLeg h (Nat.le_add_left 1 m) hπ hB hBP hall T _ _
    (fun _ z s Λ hΛ ↦ (topLegFlat_spec h hπ hB hBP hall hp hg hax z s Λ hΛ).1) _
    (fun f z s ↦ birthLegMark_map h (Nat.le_add_left 1 m) hπ hB hBP hall _ _ f z s)
    (hasBirthFormNear_birthLegMovedImage h (Nat.le_add_left 1 m) hπ hB hBP hall T _ _
      (topLegFlat_spec h hπ hB hBP hall hp hg hax))
    C rfl hax (fun _ ↦ rfl) (fun E ↦ (hjoin E).1) (fun E ↦ (hjoin E).2) M hI₀ hI₁

include hI hnat hprof in
/-- **At the top axis the squeeze reaches the weighted normalising zooms of the straight graphs**
of the chosen frames. -/
theorem isReached_topFront :
    let C := FrameChoice.ofTopFrameData T
      (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
      (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))
      (fun f z s ↦ birthLegMark_map h (Nat.le_add_left 1 m) hπ hB hBP hall
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) f z s)
      I hI (markTwistAction k (m + 1)) hdata hnat hax hplaced hmem
    ∀ M : IntervalMove C.toGraphChoice,
      (∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 0) E =
        acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T (Nat.le_add_left 1 m) _
          (hasBirthForm_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
            (topLegFlat h hπ hB hBP hall hp hg hax)
            (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) fun _ ↦ 1) (T.toSimplex E)) →
      (∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 1) E = C.intervals E) →
      ∀ (N : NormalNumbers T) (K : CoordinateFactors k (m + 1) T)
        (base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ)
        (hbase : ∀ {L} (E : T.Data L), ContDiff ℝ ∞ (base E))
        (hpoint : ∀ {L} (E : T.Data L) (s : ExtSimplex L.unop.len),
          C.toGraphChoice.point E s = euclidVectorL (k + (m + 2)) (base E s.1))
        (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : T.Data L),
          (N.weightedZoom K C.toGraphChoice base hbase hpoint).labelled w E ∈
            (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
              newPart h.mem_of_simplicial d).obj L),
        SimplexData.Stage.IsReached
          (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB (Nat.le_add_left 1 m)
            (isGoodOffHorizontal_classCondition _ _) hBP h T)
          ((N.weightedZoom K C.toGraphChoice base hbase hpoint).toGraphChoice hzoom).stage := by
  intro C M hI₀ hI₁ N K base hbase hpoint hzoom
  exact (isReached_straightStage_topChosen h hπ hB hBP hall T hp hg hax I hI hdata hnat hplaced
    hmem hprof M hI₀ hI₁).graphZoom _ hzoom (fun _ E ↦ C.toGraphChoice.toSimplex_stage _ E)
    (fun _ E s ↦ N.weightedZoom_zero K C.toGraphChoice base hbase hpoint E s)
    fun _ E q ↦ N.follow_weightedZoom_zero K C.toGraphChoice base hbase hpoint E q

end TangleGeneral.Higher

end
