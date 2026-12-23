import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MemberNatural
import Canon.TangleGeneral.Generation.Proofs.BirthPath.EdgeTime
import Canon.TangleGeneral.Generation.Proofs.Classes.MovedMarks

/-!
# The halves drawn as curves with extrema

A configuration with margins, with a selection of the cell of the time, an edge and signed turns,
is drawn as the union of its pieces in the selected standard intervals of time, moved up by four
times the time along the edge.  All horizontal points are minima or marked maxima, so this is a
map of the source of the halves with the edge and the turns into the curves with extrema.

## Main definitions

* `TangleGeneral.DimensionOne.timeShift`: the move of the heights along an edge.
* `TangleGeneral.DimensionOne.shiftedMember`: the drawing at one simplex.
* `TangleGeneral.DimensionOne.halfReading`: **the halves as curves with extrema**.

## Main results

* `TangleGeneral.DimensionOne.shiftedMember_spatial`, `shiftedMember_reindex`: naturality.
* `TangleGeneral.DimensionOne.shiftedMember_const_zero`: nothing moves over the start of the edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {K K' : Fin (k + 1) → SimplexCategory} {l l' : SimplexCategory}

/-- **The move of the heights by four times the time along an edge.** -/
def timeShift (k : ℕ) (l : SimplexCategory) (φ : l ⟶ ⦋1⦌) : BoxMove (k + 1) l.len :=
  BoxMove.zoom (fun i s ↦ (if i = Fin.last k then -4 else 0) * edgeTime l φ s.1) (fun _ _ ↦ 1)
    (fun _ ↦ ⟨_, contDiff_const.mul (contDiff_edgeTime l φ), fun _ ↦ rfl⟩)
    (fun _ ↦ ExtSimplex.isSmooth_const _) fun _ _ ↦ one_pos

/-- The heights move down to those of the unmoved curves. -/
theorem timeShift_toFun_last (φ : l ⟶ ⦋1⦌) (s : ExtSimplex l.len) (t : ℝ) :
    (timeShift k l φ).toFun (Fin.last k) s t = t - 4 * edgeTime l φ s.1 := by
  simp [timeShift, BoxMove.zoom, sub_eq_neg_add]

/-- The horizontal coordinates do not move. -/
theorem timeShift_toFun_castSucc (φ : l ⟶ ⦋1⦌) (i : Fin k) (s : ExtSimplex l.len) (t : ℝ) :
    (timeShift k l φ).toFun i.castSucc s t = t := by
  simp [timeShift, BoxMove.zoom, (Fin.castSucc_lt_last i).ne]

/-- The moves commute with maps of simplices. -/
theorem timeShift_spatial (θ : l' ⟶ l) (φ : l ⟶ ⦋1⦌) :
    (timeShift k l φ).spatial θ.toOrderHom = timeShift k l' (θ ≫ φ) := by
  refine BoxMove.ext (funext fun i ↦ funext fun s ↦ funext fun t ↦ ?_)
  simp [timeShift, BoxMove.zoom, BoxMove.spatial, edgeTime_comp θ φ s]

/-- The selected standard intervals of time. -/
abbrev halfInterval (l : ℕ) {a : SimplexCategory} (ψ : a ⟶ ⦋1⦌) : IntSimplex a.len l :=
  (standardIntervals 1 l).reindex ψ.toOrderHom

/-- They avoid zero. -/
theorem halfInterval_ne_zero {a : SimplexCategory} (ψ : a ⟶ ⦋1⦌) (s : ExtSimplex l.len)
    (j : Fin (a.len + 1)) :
    0 < (halfInterval l.len ψ).a j s ∨ (halfInterval l.len ψ).b j s < 0 := by
  show 0 < 4 * (((ψ.toOrderHom j : Fin 2) : ℕ) : ℝ) - 3 ∨
    4 * (((ψ.toOrderHom j : Fin 2) : ℕ) : ℝ) - 1 < 0
  rcases Fin.exists_fin_two.1 ⟨ψ.toOrderHom j, rfl⟩ with h | h <;> rw [h] <;> norm_num

/-- The turns of a simplex of turns with signs. -/
abbrev signedTurnsOf (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l)) :
    C(ExtSimplex l.len, Turn 0 k) :=
  ContinuousMap.fst.comp (show C(ExtSimplex l.len, Turn 0 k × Bool) from u.1)

/-- Their signs. -/
abbrev signsOf (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l)) :
    C(ExtSimplex l.len, Bool) :=
  ContinuousMap.snd.comp (show C(ExtSimplex l.len, Turn 0 k × Bool) from u.1)

variable {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l.len}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (ψ : K (Fin.last k) ⟶ ⦋1⦌) (φ : l ⟶ ⦋1⦌)
  (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l))

/-- **The drawing at one simplex.** -/
def shiftedMember : MarkedSimplex (fun i ↦ (K i).len) l.len :=
  (timeShift k l φ).moveMarked
    (halfMember hm (signedTurnsOf u) u.2 (halfInterval l.len ψ) (halfInterval_ne_zero ψ)
      (signsOf u))

/-- **All horizontal points of the drawing are minima and marked maxima.** -/
theorem hasPoints_shiftedMember : (shiftedMember hm ψ φ u).HasPoints extremumPoint :=
  BoxMove.hasPoints_moveMarked isMovedCondition_extremumPoint _ (hasPoints_halfMember hm _ _ _ _ _)

/-- **Over the start of the edge nothing moves.** -/
theorem shiftedMember_const_zero :
    shiftedMember hm ψ (SimplexCategory.const l ⦋1⦌ 0) u =
      halfMember hm (signedTurnsOf u) u.2 (halfInterval l.len ψ) (halfInterval_ne_zero ψ)
        (signsOf u) :=
  BoxMove.moveMarked_of_forall_eq _
    (fun i s t ↦ by simp [timeShift, BoxMove.zoom, edgeTime_const]) _

/-- **The drawing commutes with maps of simplices.** -/
theorem shiftedMember_spatial (θ : l' ⟶ l)
    (hm' : HasMargins (K := fun i ↦ K i.castSucc) (σ.spatial θ.toOrderHom).I
      (toColouredSpread (σ.spatial θ.toOrderHom))) :
    (shiftedMember hm ψ φ u).spatial θ.toOrderHom =
      shiftedMember hm' ψ (θ ≫ φ) ((smoothSignedTurnSet 0 k : SSet.{0}).map θ.op u) := by
  rw [shiftedMember, shiftedMember, BoxMove.moveMarked_spatial, timeShift_spatial]
  exact congrArg _ (halfMember_spatial hm (signedTurnsOf u) u.2 (halfInterval l.len ψ)
    (halfInterval_ne_zero ψ) (signsOf u) θ.toOrderHom hm' _ _
    (fun s j ↦ halfInterval_ne_zero ψ s j) (fun _ ↦ rfl) _ fun _ ↦ rfl)

/-- **The drawing commutes with selected intervals.** -/
theorem shiftedMember_reindex (g : ∀ i, K' i ⟶ K i)
    (hm' : HasMargins (K := fun i ↦ K' i.castSucc)
      (selectedPoints (fun i ↦ (g i).toOrderHom) σ).I
      (toColouredSpread (selectedPoints (fun i ↦ (g i).toOrderHom) σ))) :
    (shiftedMember hm ψ φ u).reindex (fun i ↦ (g i).toOrderHom) =
      shiftedMember hm' (g (Fin.last k) ≫ ψ) φ u := by
  rw [shiftedMember, shiftedMember, BoxMove.moveMarked_reindex]
  exact congrArg _ (halfMember_reindex hm (signedTurnsOf u) u.2 (halfInterval l.len ψ)
    (halfInterval_ne_zero ψ) (signsOf u) (fun i ↦ (g i).toOrderHom) hm' fun s j ↦
    halfInterval_ne_zero (g (Fin.last k) ≫ ψ) s j)

variable (k) in
/-- The halves drawn as marked curves. -/
def halfReading : (halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙
    tensorRight (smoothSignedTurnSet 0 k : SSet.{0}) ⟶ (maximaCurves k).toDiagram where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        ⟨shiftedMember (K := K.unop) z.1.1.1.2 z.1.1.2.down (SSet.stdSimplex.objEquiv z.1.2) z.2,
          hasPoints_shiftedMember _ _ _ _⟩
      naturality := fun L L' f ↦ by
        ext z : 3
        exact Subtype.ext (shiftedMember_spatial (K := K.unop) z.1.1.1.2 z.1.1.2.down
          (SSet.stdSimplex.objEquiv z.1.2) z.2 f.unop _).symm }
  naturality K K' a := by
    ext L z : 4
    exact Subtype.ext (shiftedMember_reindex (K := K.unop) (K' := K'.unop) z.1.1.1.2 z.1.1.2.down
      (SSet.stdSimplex.objEquiv z.1.2) z.2 a.unop _).symm

end TangleGeneral.DimensionOne
