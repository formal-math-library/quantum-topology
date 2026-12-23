import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelEnd
import Canon.TangleGeneral.Higher.Proofs.Birth.TailReach
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezeEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.WaitingTurns

/-!
# The end of the tail of a meet

When relabelled graphs have waited and lie over planes of frames of a meet, with the height, marks
and intervals of the starts before the factors of the squeeze, scaling by the factors and moving
the turns gives a deformation which ends at the starts of the long boxes of the parameters read from
the families, and it is reached where the waiting is.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.IsStartEnd`: graphs which end before the starts.
* `TangleGeneral.Higher.GraphChoice.meetTailStage`: **the deformation.**

## Main results

* `TangleGeneral.Higher.GraphChoice.isReached_meetTailStage`: it is reached.
* `TangleGeneral.Higher.GraphChoice.meetTailStage_eq_boxStart`: **it ends at the starts.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Matrix HigherBord HigherTangle HigherCat
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher.GraphChoice

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) (v : Mark k (m + 1))
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {r : Fin (k + (m + 1))} {S : SimplexData (Z : SSet.{0})}
  (C : GraphChoice S r) (hmem : C.RelabelMem) (hmeet : C.EndsInMeet p fun i : s ↦ g i)

/-- The parameters of data: those of their families. -/
abbrev tailFrames {L : SimplexCategoryᵒᵖ} (D : S.Data L) : (meetParameters p g s).obj L :=
  (C.endFrames hmeet).app L (S.toSimplex D)

/-- **The graphs end before the starts**: at the centre, over planes symmetric for the products of
the chosen maps, with the intervals, the height and the marks of the starts before the factors of
the squeeze. -/
structure IsStartEnd {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))) : Prop where
  /-- The centres vanish. -/
  centre_eq : ∀ x : ExtSimplex L.unop.len, C.centre (fun _ ↦ 1) D x.1 = 0
  /-- The planes are symmetric for the products. -/
  symm : ∀ (x : ExtSimplex L.unop.len) (u u' : Fin (k + (m + 1)) → ℝ),
    let F := startDir (smoothPoint (C.tailFrames hmeet D) x).1
    let G := meetEndProduct F (meetFraming (p := p) hone F) (meetMapFactor p hone F)
    C.plane (fun _ ↦ 1) D x.1 u ⬝ᵥ G *ᵥ u' = u ⬝ᵥ G *ᵥ C.plane (fun _ ↦ 1) D x.1 u'
  /-- The intervals are those of the start before the factors. -/
  intervals_eq : C.intervals (fun _ ↦ 1) D =
    meetEndIntervals hone (C.tailFrames hmeet D) c
  /-- The height is that of the start at the coordinates times the factors. -/
  height_eq : ∀ (x : ExtSimplex L.unop.len) (y : Fin (k + (m + 1)) → ℝ),
    C.height (fun _ ↦ 1) D (y, x.1) = meetStartHeight hone (C.tailFrames hmeet D)
      ((fun i ↦ squeezeScale p (meetMap p hone
        (startDir (smoothPoint (C.tailFrames hmeet D) x).1)) i * y i), x.1)
  /-- The values are the sheared marks carried by the map. -/
  value_eq : ∀ x : ExtSimplex L.unop.len,
    let A := meetValue hone (C.tailFrames hmeet D) x.1
    (sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D) x).1.1.2 =
      (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (A.comp (axisShift A))))
        (shearRowMark p A v)

variable {hone v} {slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2)))}
  (hend : ∀ {L} (D : S.Data L), C.IsStartEnd hone v hmeet D (slot D))

/-- Equal families have equal parameters. -/
theorem tailFrames_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (e : S.toSimplex D = S.toSimplex D') :
    C.tailFrames hmeet D = C.tailFrames hmeet D' := by
  simp only [tailFrames, e]

/-- The parameters are natural. -/
theorem tailFrames_comap {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L) :
    C.tailFrames hmeet (S.comap f D) =
      (meetParameters p g s).map f (C.tailFrames hmeet D) := by
  simp only [tailFrames, S.toSimplex_comap]
  exact NatTrans.naturality_apply (C.endFrames hmeet) f _

/-- The planes at the end are those of the parameters. -/
theorem plane_eq_self_iff_tailFrames {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (x : ExtSimplex L.unop.len) (y : Fin (k + (m + 1)) → ℝ) :
    C.plane (fun _ ↦ 1) D x.1 y = y ↔
      y ∈ LinearMap.range
        (startDir (smoothPoint (C.tailFrames hmeet D) x).1).toLinearMap := by
  rw [C.range_startDir_endFrames hmeet D x]
  exact ⟨fun e ↦ ⟨y, e⟩, by rintro ⟨u, rfl⟩; exact (C.isPlaneField _ D).idem x u⟩

variable (hone) in
/-- The factors of the squeeze of the parameters of the families. -/
abbrev tailFactors : CoordinateFactors k (m + 1) S :=
  CoordinateFactors.ofFrames hone (fun D ↦ C.tailFrames hmeet D)
    (fun e ↦ C.tailFrames_congr hmeet e) fun f D ↦ C.tailFrames_comap hmeet f D

variable (hscaled : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
  (C.tailFactors hone hmeet).scaled ((C.waitStage hmem).map 1 ≫
    Z.ι) w D ∈ Z.obj L)

include hend in
/-- **After the factors the turns are waiting turns.** -/
theorem hasWaitingTurns_stageAfter {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    HasWaitingTurns hone (C.tailFrames hmeet D) (endFamily
      ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled) D) := by
  rw [show endFamily
      ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled) D =
    coordinateZoom (contDiff_meetEndSizes hone (C.tailFrames hmeet D))
      (meetEndSizes_pos hone (C.tailFrames hmeet D))
      (C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ)) fun x ↦ (stepTime_mem _ x).1) from
    ((C.tailFactors hone hmeet).toSimplex_stageAfter_one _ hscaled D).trans
      (congrArg (coordinateZoom _ _) (C.toSimplex_waitStage hmem _ D))]
  exact hasWaitingTurns_coordinateZoom hone _ _
    (fun x u ↦ (C.isPlaneField _ D).idem x u) (C.plane_eq_self_iff_tailFrames hmeet D)
    (hend D).symm (hend D).height_eq
    fun q τ ↦ C.toSubmodule_label_waitStage hmeet D q τ

variable (hchange : ∀ {L} (D : S.Data L)
  (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))) × ExtSimplex L.unop.len,
    PlanePath k (m + 2)))
  (hγ : HasEndsOf (endFamily
    ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled) D) γ),
  changePaths (endFamily ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem)
    hscaled) D) γ hγ ∈ Z.obj L)

/-- **The deformation to the starts**: the scaling by the factors, then the turns move. -/
def meetTailStage : S.Stage :=
  turnEndStage hone ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled)
    (fun D ↦ C.tailFrames hmeet D) (fun e ↦ C.tailFrames_congr hmeet e)
    (fun f D ↦ C.tailFrames_comap hmeet f D)
    (fun D ↦ C.hasWaitingTurns_stageAfter hmem hmeet hend hscaled D) hchange

/-- **It is reached where the waiting is.** -/
theorem isReached_meetTailStage {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ (C.waitStage hmem)) :
    SimplexData.Stage.IsReached f₀ (C.meetTailStage hmem hmeet hend hscaled hchange) :=
  isReached_turnEndStage hone _ (fun D ↦ C.tailFrames hmeet D)
    (fun e ↦ C.tailFrames_congr hmeet e)
    (fun f D ↦ C.tailFrames_comap hmeet f D)
    (fun D ↦ C.hasWaitingTurns_stageAfter hmem hmeet hend hscaled D) hchange
    (hreach.stageAfter _ hscaled)

/-- **It ends at the starts of the long boxes.** -/
theorem meetTailStage_eq_boxStart {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (S.toSimplex ((C.meetTailStage hmem hmeet hend hscaled hchange).deform (fun _ ↦ 1) D)).1 =
      ((boxStart (meetBend hone v)).app d).app L
        (ULift.up (slot D), C.tailFrames hmeet D) := by
  set ρ := C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ)) fun x ↦ (stepTime_mem _ x).1
  have hM : ρ.M = planeGraphSet (fun _ ↦ 0) (C.plane (fun _ ↦ 1) D) (C.height (fun _ ↦ 1) D)
      ρ.I := by
    ext x
    show _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
    rw [(hend D).centre_eq x.2.2]
    exact Iff.rfl
  obtain ⟨eI, eM, emark⟩ := coordinateZoom_isStart hone (C.tailFrames hmeet D) (slot D)
    (fun _ ↦ v) ρ (hend D).intervals_eq hM (C.plane_eq_self_iff_tailFrames hmeet D)
    (fun x y _ ↦ (hend D).height_eq x y) fun q ↦ (hend D).value_eq q.1.2
  have e : endFamily
      ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled) D =
      coordinateZoom (contDiff_meetEndSizes hone (C.tailFrames hmeet D))
        (meetEndSizes_pos hone (C.tailFrames hmeet D)) ρ :=
    ((C.tailFactors hone hmeet).toSimplex_stageAfter_one _ hscaled D).trans
      (congrArg (coordinateZoom _ _) (C.toSimplex_waitStage hmem _ D))
  exact turnEndStage_eq_boxStart hone _ (fun D ↦ C.tailFrames hmeet D)
    (fun e ↦ C.tailFrames_congr hmeet e)
    (fun f D ↦ C.tailFrames_comap hmeet f D)
    (fun D ↦ C.hasWaitingTurns_stageAfter hmem hmeet hend hscaled D) hchange v D (slot D)
    (e ▸ eI) (e ▸ eM) (e ▸ emark)

end TangleGeneral.Higher.GraphChoice

end
