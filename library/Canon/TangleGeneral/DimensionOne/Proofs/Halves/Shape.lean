import Canon.TangleGeneral.Local.Proofs.Grid

/-!
# The shape of a zigzag at the start of a birth

Take the cell with two intervals of the last time, times an edge, and keep its start, and away
from the start the faces without the middle time which miss an end or lie at the end.  This is the
boundary of a birth with the zigzag at its start cut at the middle time.  The two halves of the
zigzag, with this boundary away from the start, include in it locally, by the Segal condition.

## Main definitions

* `TangleGeneral.DimensionOne.longCell k`: the cell with two intervals of the last time.
* `TangleGeneral.DimensionOne.shapeStart k`: the start of the edge.
* `TangleGeneral.DimensionOne.birthShape k`, `birthShapeSplit k`: the shape and its halves.
* `TangleGeneral.DimensionOne.birthShapeOuter k`: the part without the interiors of the halves.

## Main results

* `TangleGeneral.DimensionOne.isLocal_birthShapeSplit`: the halves include locally.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift)
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Local (Diagram Sub nonSpanning IsLocal isLocal_nonSpanning)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- The cell with two intervals of the last time. -/
abbrev longCell : Fin (k + 1) → SimplexCategory :=
  Function.update (cellIndex (k + 1) (k + 1)) (Fin.last k) ⦋2⦌

/-- The long cell times an edge. -/
abbrev zigzagDiagram : Diagram (k + 1) :=
  representable.{0} (longCell k) ⋙ tensorRight Δ[1]

/-- The start of the edge. -/
def shapeStart : representable.{0} (longCell k) ⟶ zigzagDiagram k where
  app _ := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  naturality _ _ _ := rfl

variable {k}

/-- A selection of the long cell avoids the middle time. -/
def AvoidsMiddle {K : Fin (k + 1) → SimplexCategory} (f : K ⟶ longCell k) : Prop :=
  ∀ x, ((f (Fin.last k)).toOrderHom x : ℕ) ≠ 1

/-- A simplex lies over the start of the edge. -/
def AtStart {l : SimplexCategoryᵒᵖ} (w : (Δ[1] : SSet.{0}).obj l) : Prop :=
  ∀ j, asOrderHom w j = 0

/-- A simplex lies over the end of the edge. -/
def AtEnd {l : SimplexCategoryᵒᵖ} (w : (Δ[1] : SSet.{0}).obj l) : Prop :=
  ∀ j, asOrderHom w j = 1

variable (k)

/-- **The boundary of a birth away from the start**: over selections avoiding the middle time, the
end of the edge and the faces that miss an end. -/
def birthSides : Sub (zigzagDiagram k) :=
  Sub.ofMem
    (fun {_ _} z ↦ AvoidsMiddle z.1.down ∧
      (AtEnd z.2 ∨ (nonSpanning (longCell k)).Mem z.1))
    (fun f _ h ↦ ⟨h.1, h.2.imp (fun h j ↦ h (f.unop.toOrderHom j))
      ((nonSpanning (longCell k)).mem_map f)⟩)
    fun a _ _ h ↦ ⟨fun x ↦ h.1 ((a.unop (Fin.last k)).toOrderHom x),
      h.2.imp id ((nonSpanning (longCell k)).mem_app a)⟩

/-- The start of the edge, over the selections with a property. -/
def startPart (S : Sub (representable.{0} (longCell k))) : Sub (zigzagDiagram k) :=
  Sub.ofMem (fun {_ _} z ↦ AtStart z.2 ∧ S.Mem z.1)
    (fun f _ h ↦ ⟨fun j ↦ h.1 (f.unop.toOrderHom j), S.mem_map f h.2⟩)
    fun a _ _ h ↦ ⟨h.1, S.mem_app a h.2⟩

/-- The selections with a missed end in the space or at a single time. -/
def halvesBoundary : Sub (representable.{0} (longCell k)) :=
  Sub.ofMem
    (fun {K _} g ↦ (∃ i : Fin k, ¬ Function.Surjective
        ((ULift.down (α := K.unop ⟶ longCell k) g) i.castSucc).toOrderHom) ∨
      ∀ x y, ((ULift.down (α := K.unop ⟶ longCell k) g) (Fin.last k)).toOrderHom x =
        ((ULift.down (α := K.unop ⟶ longCell k) g) (Fin.last k)).toOrderHom y)
    (fun _ _ h ↦ h)
    fun a _ _ h ↦ h.imp
      (fun ⟨i, hi⟩ ↦ ⟨i, fun hs ↦ hi fun y ↦
        let ⟨x, hx⟩ := hs y; ⟨(a.unop i.castSucc).toOrderHom x, hx⟩⟩)
      fun h x y ↦ h ((a.unop (Fin.last k)).toOrderHom x) ((a.unop (Fin.last k)).toOrderHom y)

/-- **The shape**: the start and the boundary away from it. -/
def birthShape : Sub (zigzagDiagram k) :=
  Sub.union (startPart k (Sub.full _)) (birthSides k)

/-- The two halves at the start and the boundary away from it. -/
def birthShapeSplit : Sub (zigzagDiagram k) :=
  Sub.union (startPart k (nonSpanning (longCell k))) (birthSides k)

/-- The part without the interiors of the two halves. -/
def birthShapeOuter : Sub (zigzagDiagram k) :=
  Sub.union (startPart k (halvesBoundary k)) (birthSides k)

/-- The halves are in the shape. -/
theorem birthShapeSplit_le : birthShapeSplit k ≤ birthShape k :=
  fun _ _ _ h ↦ h.imp (fun h ↦ ⟨h.1, trivial⟩) id

/-- The last length of the long cell. -/
theorem len_longCell_last : (longCell k (Fin.last k)).len = 2 := by
  rw [longCell, Function.update_self]

/-- The other lengths of the long cell. -/
theorem len_longCell_castSucc (i : Fin k) : (longCell k i.castSucc).len = 1 := by
  rw [longCell, Function.update_of_ne (Fin.castSucc_lt_last i).ne, cellIndex,
    if_pos (by simp)]

/-- The start has its values over the start. -/
theorem atStart_shapeStart {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (g : ((representable.{0} (longCell k)).obj K).obj l) :
    AtStart (((shapeStart k).app K).app l g).2 :=
  fun _ ↦ rfl

/-- The halves' boundary misses an end. -/
theorem halvesBoundary_le : halvesBoundary k ≤ nonSpanning (longCell k) := by
  intro K l g h
  rcases h with ⟨i, hi⟩ | h
  · refine ⟨i.castSucc, ?_⟩
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    refine hi fun y ↦ ?_
    have hy := y.isLt
    have hlen := len_longCell_castSucc k i
    rcases (show (y : ℕ) = 0 ∨ (y : ℕ) = (longCell k i.castSucc).len by omega) with hy | hy
    exacts [⟨0, hn.1.trans (Fin.ext hy.symm)⟩, ⟨_, hn.2.trans (Fin.ext hy.symm)⟩]
  · refine ⟨Fin.last k, ?_⟩
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    have e := congrArg Fin.val (hn.1.symm.trans ((h 0 _).trans hn.2))
    simp at e

/-- The outer part is in the halves. -/
theorem birthShapeOuter_le : birthShapeOuter k ≤ birthShapeSplit k :=
  fun _ _ _ h ↦ h.imp (fun h ↦ ⟨h.1, halvesBoundary_le k _ h.2⟩) id

/-- **The two halves include in the shape locally.** -/
theorem isLocal_birthShapeSplit : IsLocal (Sub.homOfLE (birthShapeSplit_le k)) := by
  refine Sub.isLocal_of_attach (shapeStart k) _
    (fun g ↦ Or.inl ⟨atStart_shapeStart k g, trivial⟩) (fun z hz ↦ ?_)
    (fun y y' _ _ e ↦ congrArg (fun p ↦ p.1) e) ?_
  · rcases hz with ⟨hz, -⟩ | hz
    · refine Or.inr ⟨z.1, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ ?_)⟩
      exact (atStart_shapeStart k z.1 j).trans (hz j).symm
    · exact Or.inl (Or.inr hz)
  · have e : Sub.preimage (shapeStart k) (birthShapeSplit k) = nonSpanning (longCell k) := by
      refine Sub.ext fun {K l} g ↦ ⟨?_, fun h ↦ Or.inl ⟨atStart_shapeStart k g, h⟩⟩
      rintro (⟨-, h⟩ | ⟨-, h | h⟩)
      · exact h
      · exact absurd ((h 0).symm.trans (atStart_shapeStart k g 0)) one_ne_zero
      · exact h
    rw [e]
    exact isLocal_nonSpanning (i := Fin.last k) (len_longCell_last k).ge

end TangleGeneral.DimensionOne
