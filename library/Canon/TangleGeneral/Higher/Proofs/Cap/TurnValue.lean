import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Higher.Proofs.Cap.Horizontal
import Canon.TangleGeneral.Higher.Proofs.Cap.Step
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Members.CellMap
import Canon.TangleGeneral.Higher.Proofs.Members.Horizontal
import Canon.TangleGeneral.Higher.Proofs.Models.Forget
import Canon.TangleGeneral.Higher.Proofs.Slots.Reading

/-!
# The cell of caps read by turns

The cell of caps has its origins as horizontal points, so its new families are read by the turns
there, and these are the turns of the frames with which it was built.  So the cell is read by a
weak equivalence.

## Main definitions

* `TangleGeneral.Higher.markedHorizontal k n`: the horizontal points of marked tangles.

## Main results

* `TangleGeneral.Higher.capMap_not_mem_unmarked`: the cell of caps is marked.
* `TangleGeneral.Higher.isWeakEquivalence_cellReading_capMap`: it is read by a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle HigherCat
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap pathStart LabelledSimplex)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (cellWith)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The horizontal points of marked tangles over the base plane. -/
abbrev markedHorizontal (k n : ℕ) :
    PointMarking (markedTangles (baseMap 0 k (n + 1)) (Mark k n)) :=
  horizontalMarking (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))

/-- A horizontal vertical space is a horizontal tangent space of the fibre, and conversely. -/
theorem horizontal_fibre_iff {K : Fin (k + (n + 1)) → ℕ} {l : ℕ}
    (σ : TangSimplex 0 k (n + 1) K l) {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hx : (((0 : Fin 0 → ℝ), y, s) : Total 0 (k + (n + 1)) l) ∈ σ.M) :
    (∀ w ∈ tangentSpace (fibre σ.M s) (euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), y)),
        w (Sum.inr (Fin.last (k + n))) = 0) ↔
      ∀ w ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), w.2 (Fin.last (k + n)) = 0 := by
  have e := σ.tangentSpace_fibre_eq
    (x := (((0 : Fin 0 → ℝ), y, s) : Total 0 (k + (n + 1)) l)) hx
  dsimp only at e
  rw [e]
  exact ⟨fun h w hw ↦ h (euclid 0 _ w) ⟨w, hw, rfl⟩,
    fun h _ ⟨w, hw, e⟩ ↦ e ▸ h w hw⟩

variable (v : Mark k n)

/-- The origins of a cap, as horizontal points. -/
def capOrigin {L : SimplexCategoryᵒᵖ} (u : (smoothFrameSet k n : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, HorizontalPoint (capMember u)) :=
  Member.bowlOrigin (contDiff_frameDir u) (frameTurn u.1) (injective_frameTurn u.1)
    (frameTurn_zero u.1) (frameTurn_one u.1) (fun i ↦ (capLengths_eq i).le)
    fun i ↦ by rw [capLengths_eq i]; exact one_ne_zero

/-- **The origins of the cell of caps are marked.** -/
theorem isPoint_capMap_origin {L : SimplexCategoryᵒᵖ} (u : (smoothFrameSet k n : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) :
    (markedHorizontal k n).IsPoint
      (((capMap v).app (op (cellIndex (k + n + 1) (k + n + 1)))).app L
        (ULift.up (𝟙 _), u)) 0 s := by
  have e : (capMember u).reindex (fun _ ↦ OrderHom.id) = capMember u :=
    TangSimplex.reindex_id _
  have h0 : (capOrigin u s).1.1.1 = euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), 0) :=
    (map_zero (euclid 0 (k + (n + 1)))).symm
  have hp : (((0 : Fin 0 → ℝ), 0, s) : Total 0 (k + (n + 1)) L.unop.len) ∈ (capMember u).M := by
    have h := (capOrigin u s).1.2
    rw [h0] at h
    exact h
  have hh := (capOrigin u s).2
  rw [h0] at hh
  show ((0 : Fin 0 → ℝ), (0 : Fin (k + (n + 1)) → ℝ), s) ∈
      ((capMember u).reindex fun _ ↦ OrderHom.id).M ∧
    ∀ w ∈ verticalSpace ((capMember u).reindex fun _ ↦ OrderHom.id).M
      ((0 : Fin 0 → ℝ), (0 : Fin (k + (n + 1)) → ℝ), s), w.2 (Fin.last (k + n)) = 0
  rw [e]
  exact ⟨hp, (horizontal_fibre_iff (capMember u) hp).1 hh⟩

/-- **The cell of caps is marked.** -/
theorem capMap_not_mem_unmarked (L : SimplexCategoryᵒᵖ)
    (u : (smoothFrameSet k n : SSet.{0}).obj L) : ¬ (markedHorizontal k n).unmarked.Mem
      (((capMap v).app (op (cellIndex (k + n + 1) (k + n + 1)))).app L (ULift.up (𝟙 _), u)) :=
  fun h ↦ h 0 (stdToExt (stdSimplex.vertex 0)) (isPoint_capMap_origin v u _)

variable {W : Sub (markedTangles (baseMap 0 k (n + 1)) (Mark k n))}
  (h : IsCentredStep (markedHorizontal k n) W)
  (hφ : ∀ {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L),
      W.Mem (((capMap v).app K).app L z))

/-- **The caps read back their frames.** -/
theorem cellReading_capMap :
    h.cellReading (capTurnValue k n) (capMap v) hφ (capMap_not_mem_unmarked v) =
      (smoothFrameSet k n).ι ≫ extSing.map CapFrames.plane := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ContinuousMap.ext fun s ↦ ?_
  let z := (h.cellMembers (capMap v) hφ (capMap_not_mem_unmarked v)).app L u
  have hc : h.centre z s = 0 :=
    ((h.isPoint_iff_centre z 0 s).1 (isPoint_capMap_origin v u s)).symm
  show (capTurnValue k n).value z.1 ⟨(h.centre z s, s), h.isPoint_centre z s⟩ = _
  rw [show (⟨(h.centre z s, s), h.isPoint_centre z s⟩ : (markedHorizontal k n).Point z.1) =
    ⟨(0, s), isPoint_capMap_origin v u s⟩ from Subtype.ext (Prod.ext hc rfl)]
  refine Eq.trans ?_ (ContinuousMap.congr_fun (Member.readCapTurn_bowlTangle
    (contDiff_frameDir u) (frameTurn u.1) (injective_frameTurn u.1) (frameTurn_zero u.1)
    (frameTurn_one u.1) (fun i ↦ (capLengths_eq i).le)
    fun i ↦ by rw [capLengths_eq i]; exact one_ne_zero) s)
  exact Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- **The cell of caps is read by a weak equivalence.** -/
theorem isWeakEquivalence_cellReading_capMap :
    Canon.IsWeakEquivalence
      (h.cellReading (capTurnValue k n) (capMap v) hφ (capMap_not_mem_unmarked v)) := by
  rw [cellReading_capMap]
  exact isWeakEquivalence_smoothFrameSet_read

end TangleGeneral.Higher
