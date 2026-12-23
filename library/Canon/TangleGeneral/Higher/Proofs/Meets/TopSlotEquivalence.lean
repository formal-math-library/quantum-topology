import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMember
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TopFrames
import Canon.TangleGeneral.Higher.Proofs.Slots.SlotEquivalence

/-!
# The slots of the first cells at the top of a meet are read by weak equivalences

At the end of straightening a family of a slot of the top index is that of its data of the last
stage: its saddle is the model over the frames of the graph, its marks are those at the centre and
its paths are the planes of the kept paths of frames, pushed onto the tangent planes.  As
forgetting the choices is homotopic to this stage, and the data of the top index are read by a weak
equivalence, the signed reading of the slot is a weak equivalence.

## Main results

* `TangleGeneral.Higher.topStage_upTo_five`: **the last stage is a family of the data.**
* `TangleGeneral.Higher.isWeakEquivalence_slotSignedReading`: **the signed reading of a slot is a
  weak equivalence.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle HigherCat CobordismGeneral
open TangleGeneral.Labels (baseMap LabelledSimplex)
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {g : ℕ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a : Finset ℕ}
  {J : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 2)) (k + (n + 2))) J}

/-- The path of a label at the end, with the shear onto the tangent plane at its point, of any
frames with the planes of those at the end. -/
theorem SaddleGraph.path_stagedLabel_planeShift {n j l : ℕ} {V X : Type} [TopologicalSpace V]
    [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (Labels.pathStart (markProj π V)) K l}
    {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    {Γ : SaddleGraph k n j l} (P : Γ.StraightPath) (h : Γ.IsLift σ.toPBordSimplex ρ near)
    {I : ∀ i, IntSimplex (K i) l}
    (hs : ∀ s w, ((Γ.staged P (Progress.upTo l 5)).point w s, s) ∈ boxFamily I →
      ‖(1 - (Progress.upTo l 5).step 1 s) • w‖ < ρ s)
    (act : C(ExtSimplex l × V, V)) (hflat : ∀ s, Γ.restSlope 0 s = 0)
    {x : C(ExtSimplex l, CapFrames k n)} (hx : Γ.IsCentreFrames x)
    (hc : ∀ s hm τ, (σ.label ⟨(euclidVectorL _ (Γ.centre s), s), hm⟩).1.2 τ =
      (CapFrames.plane (x s)).1 τ)
    {y : C(ExtSimplex l, CapFrames k n)}
    (hy : ∀ s, CapFrames.plane (y s) = CapFrames.plane (Γ.endFrames hx s))
    (p : (Γ.staged P (Progress.upTo l 5)).toGraph.Points I) (τ : unitInterval) :
    ∃ hh, (stagedLabel P (Progress.upTo l 5) h hs act p).1.2 τ =
      pushPlane (1 + (1 - (τ : ℝ)) • (Γ.staged P (Progress.upTo l 5)).planeShift
          ((Γ.staged P (Progress.upTo l 5)).pointCoord p) p.1.2)
        ((CapFrames.plane (y p.1.2)).1 τ) hh := by
  obtain ⟨hh, e⟩ := Γ.path_stagedLabel_flat P h hs act hflat hx hc p τ
  rw [hy]
  simp only [planeShift, euclidShift, pointCoord, ContinuousLinearMap.comp_assoc]
  exact ⟨hh, e⟩

/-- **The end of straightening is a family of the data** when its intervals, centre, frames,
height and marks are theirs, and their frames are those at the end of frames whose planes are
the paths at the centres. -/
theorem straightenSaddle_eq_topMember {L : SimplexCategoryᵒᵖ}
    (x : C(ExtSimplex L.unop.len, CapFrames k (n + 1)))
    (hx : ExtSimplex.IsSmooth fun s ↦ startDir (x s))
    (w : C(ExtSimplex L.unop.len, Mark k (n + 1)))
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 2)
      (Labels.pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))))
      (fun i ↦ (J.unop i).len) L.unop.len}
    {ρ : ExtSimplex L.unop.len → ℝ}
    {near : Set ((Fin (k + (n + 2)) → ℝ) × ExtSimplex L.unop.len)}
    {Γ : SaddleGraph k (n + 1) (n + 2) L.unop.len} (P : Γ.StraightPath)
    (h : Γ.IsLift σ.toPBordSimplex ρ near) {I : ∀ i, IntSimplex (J.unop i).len L.unop.len}
    (hs : ∀ s v, ((Γ.staged P (Progress.upTo L.unop.len 5)).point v s, s) ∈ boxFamily I →
      ‖(1 - (Progress.upTo L.unop.len 5).step 1 s) • v‖ < ρ s)
    (act : C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)))
    (hI : (Γ.staged P (Progress.upTo L.unop.len 5)).toGraph.IsPlacedIn I)
    (eI : I = JetFamily.slotIntervals t.1 L.unop.len)
    (hc : ∀ s, (Γ.staged P (Progress.upTo L.unop.len 5)).centre s = 0)
    (hr : ∀ v s, (Γ.staged P (Progress.upTo L.unop.len 5)).rest v s =
      (∑ r, morseWeight k (n + 1) (n + 2) r *
        (Γ.staged P (Progress.upTo L.unop.len 5)).frame s v r.castSucc ^ 2) • lastUnit k (n + 1))
    (hflat : ∀ s, Γ.restSlope 0 s = 0) {x₀ : C(ExtSimplex L.unop.len, CapFrames k (n + 1))}
    (hx₀ : Γ.IsCentreFrames x₀)
    (hpath : ∀ s hm τ, (σ.label ⟨(euclidVectorL _ (Γ.centre s), s), hm⟩).1.2 τ =
      (CapFrames.plane (x₀ s)).1 τ)
    (hy : ∀ s, x s = Γ.endFrames hx₀ s)
    (hmark : ∀ p, (SaddleGraph.stagedLabel P (Progress.upTo L.unop.len 5) h hs act p).1.1.2 =
      w p.1.2) :
    (SaddleGraph.straightenSaddle P (Progress.upTo L.unop.len 5) h hs act hI :
      ((markedTangles (baseMap 0 k (n + 2)) (Mark k (n + 1))).obj J).obj L) =
        topMember t x hx w :=
  labelled_eq_topMember t x hx w eI hc
    (fun s ↦ (Γ.endFrames_zero hx₀ s).symm.trans (congrArg (fun f ↦ f.1 0) (hy s).symm)) hr hI _
    (SaddleGraph.toSubmodule_stagedLabel P _ h hs act) hmark
    fun p τ ↦ Γ.path_stagedLabel_planeShift P h hs act hflat hx₀ hpath
      (fun s ↦ congrArg CapFrames.plane (hy s)) p τ

section Generic

variable {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2))}
  {hle : ∀ {U e v}, (filtrationCondition k (n + 1) (n + 2)).Good U e v →
    (middleMeet k (n + 1) g (n + 2) a).Good U e v}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle (n + 2) t} (S : SlotSaddles q)
  (hflat : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L) s, (S.graph y).restSlope 0 s = 0)
  (hx : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L), (S.graph y).IsCentreFrames
    (CapTurn.frames.comp (slotTurn h₀ hle t (q.app L y))))
  {L : SimplexCategoryᵒᵖ} (u : (topSlotRates S).obj L)

/-- The intervals of the last stage are the selected standard ones. -/
theorem topStageTimes_upTo_five :
    topStageTimes u (Progress.upTo L.unop.len 5) = JetFamily.slotIntervals t.1 L.unop.len :=
  funext fun i ↦ by
    simp only [movedIntervals]
    split_ifs <;> exact IntSimplex.ext
      (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
      (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])

/-- **The last stage is a family of the data.** -/
theorem topStage_upTo_five :
    topStage u (Progress.upTo L.unop.len 5) (topMarkMoves S hflat) =
      topSlotMember t (topDataFrames ((topEndData S hflat hx).app L u))
        ((topEndData S hflat hx).app L u).2 (topDataMark ((topEndData S hflat hx).app L u))
        (fun s ↦ (topDataOf ((topEndData S hflat hx).app L u) s).2) h₀ hle := by
  refine Subtype.ext (Subtype.ext ?_)
  let Γ := S.graph (topBase u)
  exact straightenSaddle_eq_topMember (topDataFrames ((topEndData S hflat hx).app L u))
    ((topEndData S hflat hx).app L u).2 (topDataMark ((topEndData S hflat hx).app L u))
    (Γ.topPath (Nat.lt_succ_self (n + 1))) (S.isLift (topBase u)) (norm_contract_topStage u _)
    ((topMarkMoves S hflat).act u (Progress.upTo L.unop.len 5))
    ((isThin_topStage u _).isPlacedIn_top (Nat.lt_succ_self (n + 1)))
    (topStageTimes_upTo_five S u)
    (fun s ↦ Γ.centre_staged_upTo_five _ s)
    (fun v s ↦ Γ.rest_staged_topPath_upTo_five (Nat.lt_succ_self (n + 1)) v s)
    (hflat (topBase u)) (hx (topBase u)) (fun s hm σ ↦ path_label_topFamily S u s hm σ)
    (fun _ ↦ rfl)
    fun p ↦ (SaddleGraph.mark_stagedLabel _ _ _ _ _ p).trans (topMarkAct_upTo_five u _ _)

end Generic

variable (hone : ∃ i : a, g i = 1)

/-- The step of the filtration at the top of a meet is good away from the horizontal points. -/
theorem isGoodOffHorizontal_topStep :
    IsGoodOffHorizontal (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2)) :=
  isGoodOffHorizontal_classCondition _ _

/-- The step of the filtration at the top of a meet lies in its middle. -/
theorem good_middleMeet_topStep {U e v}
    (h : (filtrationCondition k (n + 1) (n + 2)).Good U e v) :
    (middleMeet k (n + 1) g (n + 2) a).Good U e v :=
  good_middleMeet_of_filtrationCondition h

/-- The saddle graphs of a slot of the first cells at the top of a meet. -/
abbrev topMeetSaddles :
    SlotSaddles (SaddleSource.graphsProj (hasPatches_morseSlotSource
      (@isGoodOffHorizontal_topStep k n) (@good_middleMeet_topStep k n g a) le_rfl t)) :=
  slotSaddles (@isGoodOffHorizontal_topStep k n) (@good_middleMeet_topStep k n g a) le_rfl t

/-- At their centres they do not tilt. -/
theorem restSlope_zero_topMeetSaddles ⦃L : SimplexCategoryᵒᵖ⦄
    (y : (SaddleSource.graphs (hasPatches_morseSlotSource (@isGoodOffHorizontal_topStep k n)
      (@good_middleMeet_topStep k n g a) le_rfl t)).obj L)
    (s : ExtSimplex L.unop.len) :
    ((topMeetSaddles (g := g) (a := a) (t := t)).graph y).restSlope 0 s = 0 :=
  restSlope_zero_slotSaddles (@isGoodOffHorizontal_topStep k n) (@good_middleMeet_topStep k n g a)
    le_rfl t (Nat.lt_succ_self (n + 1)) y s

variable (t) in
/-- **The signed reading of a slot is a weak equivalence.** -/
theorem isWeakEquivalence_slotSignedReading :
    Canon.IsWeakEquivalence (slotSignedReading (g := g) (a := a) t hone) := by
  let S := topMeetSaddles (g := g) (a := a) (t := t)
  let hx := fun (L : SimplexCategoryᵒᵖ) y ↦
    isCentreFrames_slotSaddles (@isGoodOffHorizontal_topStep k n)
      (@good_middleMeet_topStep k n g a) le_rfl t (L := L) y
  refine isWeakEquivalence_of_section (m := topToSlot g a t)
    (p := topForget S (Nat.lt_succ_self (n + 1)) le_rfl ≫ SaddleSource.graphsProj _)
    (q := topEndData S restSlope_zero_topMeetSaddles hx) ?_
    ((isWeakEquivalence_topForget S _ _).comp (SaddleSource.isWeakEquivalence_graphsProj _)) ?_
  · rw [topToSlot_slotSignedReading]
    exact isWeakEquivalence_topDataSet_read _ hone
  · refine Eq.trans (congrArg HigherCat.HomotopyClass.mk ?_)
      (topMarkMoves S restSlope_zero_topMeetSaddles).mk_straightMap_five
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    exact (topStage_upTo_five S restSlope_zero_topMeetSaddles hx u).symm

end TangleGeneral.Higher

end
