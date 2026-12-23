import Canon.TangleGeneral.Higher.Proofs.Meets.EndMember
import Canon.TangleGeneral.Higher.Proofs.Meets.JetEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotEquivalence

/-!
# The slots of the first cells in a meet are read by weak equivalences

At the end of straightening a family of a slot in a meet its saddle is that of the jets at which
the path ends, with their marks and with the kept paths at the centre.  So the last stage is the
families of the slot of these jets, and the slot is read by all turns of the meet.

## Main results

* `TangleGeneral.Higher.slotJetMap_jetToSlot`: **the last stage factors through jets.**
* `TangleGeneral.Higher.isWeakEquivalence_slotTurnReading`: **the reading of a slot is a weak
  equivalence.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle HigherCat CobordismGeneral
open TangleGeneral.Labels (baseMap LabelledSimplex)
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Continuous

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) (hp : (p : ℕ) ≤ m)
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K)

/-- **The jets at the ends of straightening a slot of the first cells.** -/
abbrev meetJetMap :
    pathRates (meetZoomPaths (g := g) (s := s) hone hp t) (Nat.succ_le_succ hp) ⟶
      jetSet p g s hp :=
  (meetSaddles (g := g) (s := s) hp t).slotJetMap hp hone
    (fun _ y r z hz ↦ restSlope_slotSaddles_eq_zero (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetIndex hp) t y r hz)
    fun _ y ↦ isCentreFrames_slotSaddles (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetTop hp) t y

/-- The intervals of the last stage are the selected standard ones. -/
theorem stageTimes_upTo_five {L : SimplexCategoryᵒᵖ}
    (u : (pathRates (meetZoomPaths (g := g) (s := s) hone hp t) (Nat.succ_le_succ hp)).obj L) :
    stageTimes u (Progress.upTo L.unop.len 5) = JetFamily.slotIntervals t.1 L.unop.len :=
  funext fun i ↦ by
    simp only [movedIntervals]
    split_ifs <;> exact IntSimplex.ext
      (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
      (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])

/-- **The last stage factors through the jets.** -/
theorem slotJetMap_jetToSlot :
    meetJetMap (g := g) (s := s) hone hp t ≫ jetToSlot hp hone t =
      pathStraightMap (meetZoomMoves (g := g) (s := s) hone hp t) 5 := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
  let S := meetSaddles (g := g) (s := s) hp t
  have hT := fun (L : SimplexCategoryᵒᵖ) (y : (SaddleSource.graphs (hasPatches_morseSlotSource
      (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetTop hp) t)).obj L) r z
      (hz : z ∈ (S.graph y).others r) ↦
    restSlope_slotSaddles_eq_zero (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetIndex hp) t y r hz
  let y := ratesBase u
  let Γ := ratesGraph u
  let F := S.zoomJets (Nat.succ_le_succ hp) hone hT y
  have key : ∀ (z : JetFamily (Nat.succ_le_succ hp) (fun i : s ↦ g i) L.unop.len)
      (x : C(ExtSimplex L.unop.len, CapFrames k (m + 1))) (hx : ∀ r, (x r).1 0 = z.tangent r),
      z = F → x = S.keptPaths hp hone
        (fun _ y ↦ isCentreFrames_slotSaddles (@isGoodOffHorizontal_meetStep k m p)
          (@good_middleMeet_meetStep k m p g s)
          (index_succ_le_meetTop hp) t y) y →
      z.member t hone x hx = pathStageFamily u (Progress.upTo L.unop.len 5)
        ((meetZoomMoves (g := g) (s := s) hone hp t).act u (Progress.upTo L.unop.len 5)) := by
    intro z x hx ez ex
    subst ez ex
    refine (SaddleGraph.straightenSaddle_zoomPath_eq_member (hj := Nat.succ_le_succ hp) t Γ
      (hT L y.1.1.1.1) (isSmooth_endFactor y.1.1) (isSmooth_endScale y.1.1)
      (isMeetEnd_endFactor y.1.1) (slotScale_pos y) y.2.1
      (fun r ↦ ⟨_, isMatchedForm_slotScale y r⟩) hone ((S.scaledEnds _ hone).isLift y)
      (stageTimes_upTo_five hone hp t u) _ (fun r w ↦ S.meetMove_upTo_five _ hone hT y r w) _
      (isCentreFrames_slotSaddles (@isGoodOffHorizontal_meetStep k m p)
        (@good_middleMeet_meetStep k m p g s)
        (index_succ_le_meetTop hp) t y.1.1.1.1) (fun r hr τ ↦ ?_)
      ⟨endScale y.1.1, (isSmooth_endScale y.1.1).continuous⟩ (fun _ ↦ rfl)
      (fun r ↦ by rw [SlotSaddles.keptPaths]) hx).symm
    have e : Γ.centre r = morseCentre (π := baseMap 0 k (m + 2))
        (@isGoodOffHorizontal_meetStep k m p)
        (@good_middleMeet_meetStep k m p g s) ((p : ℕ) + 1)
        ((SaddleSource.graphsProj _).app L y.1.1.1.1).1 r :=
      congrFun (S.centre_eq y.1.1.1.1) r
    have hr' := hr
    rw [e] at hr'
    refine Eq.trans ?_ (path_label_slotTurn (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s) t
      ((SaddleSource.graphsProj _).app L y.1.1.1.1) r hr' τ)
    exact congrArg (fun z : Labels.PathSpace (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))) ↦
      z.1.2 τ)
      (LabelledSimplex.label_congr _ (Prod.ext (congrArg (euclidVectorL (k + (m + 2))) e) rfl))
  exact Subtype.ext (Subtype.ext (key _ _ (jetUndone_zero _)
    (S.jetFamilyOf_slotJetMap hp hone (fun _ y r z hz ↦ hT _ y r z hz)
      (fun _ y ↦ isCentreFrames_slotSaddles (@isGoodOffHorizontal_meetStep k m p)
        (@good_middleMeet_meetStep k m p g s)
        (index_succ_le_meetTop hp) t y) u)
    (S.jetUndone_slotJetMap hp hone (fun _ y r z hz ↦ hT _ y r z hz)
      (fun _ y ↦ isCentreFrames_slotSaddles (@isGoodOffHorizontal_meetStep k m p)
        (@good_middleMeet_meetStep k m p g s)
        (index_succ_le_meetTop hp) t y) u)))

include hp in
/-- **The reading of a slot is a weak equivalence.** -/
theorem isWeakEquivalence_slotTurnReading :
    Canon.IsWeakEquivalence (slotTurnReading (p := p) hone t) :=
  isWeakEquivalence_slotTurnReading_of_factor hone hp t _ (slotJetMap_jetToSlot hone hp t)

end TangleGeneral.Higher

end
