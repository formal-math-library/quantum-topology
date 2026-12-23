import Canon.TangleGeneral.Higher.Proofs.Birth.SlotStarts
import Canon.TangleGeneral.Higher.Proofs.Birth.Step

/-!
# The starts of long boxes at the slots of the middle

The start of a long box over parameters, which is new in the middle, and formed with stars off
its boundary, gives on every slot of the new middle part at the births the models of the
parameters.  So a reading of that part which reads the starts by a weak equivalence is one on the
slot, as soon as a chain of deformations ends there at these starts.

## Main definitions

* `TangleGeneral.Higher.boxStart`: **the start, over the cell of a slot.**

## Main results

* `TangleGeneral.Higher.boxStart_mem_birthPart`: off the boundary it is in the part at the births.
* `TangleGeneral.Higher.isWeakEquivalence_boxSlot_reading`: **the leg at a slot from a chain.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

/-- The boundary of a representable does not depend on how its multi-index is written. -/
theorem isOnBoundary_eqToHom {N : ℕ} {a b : Fin N → SimplexCategory} (e : a = b)
    {T : SSet.{0}} {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj L) :
    IsOnBoundary b (((Functor.whiskerRight (eqToHom (congrArg HigherCat.representable.{0} e))
        (tensorRight T)).app K).app L z).1.down ↔ IsOnBoundary a z.1.down := by
  subst e
  rfl

/-- Cells at their own multi-index are those at the other. -/
theorem eqToHom_app_id {N : ℕ} {a b : Fin N → SimplexCategory} (e : a = b) {T : SSet.{0}}
    {F : Local.Diagram N} (φ : HigherCat.representable.{0} b ⋙ tensorRight T ⟶ F)
    (G : Sub F) {L : SimplexCategoryᵒᵖ} (u : T.obj L) :
    G.Mem (((Functor.whiskerRight (eqToHom (congrArg HigherCat.representable.{0} e))
        (tensorRight T) ≫ φ).app (op a)).app L (ULift.up (𝟙 _), u)) ↔
      G.Mem ((φ.app (op b)).app L (ULift.up (𝟙 _), u)) := by
  subst e
  rfl

/-- Changing the name of the multi-index keeps the parameters. -/
theorem eqToHom_app_snd {N : ℕ} {a b : Fin N → SimplexCategory} (e : a = b) {T : SSet.{0}}
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj L) :
    (((Functor.whiskerRight (eqToHom (congrArg HigherCat.representable.{0} e))
      (tensorRight T)).app K).app L z).2 = z.2 := by
  subst e
  rfl

variable {k m : ℕ} {T : SSet.{0}}
  (H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (T ⊗ Δ[1]) ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)))

/-- **The start of a long box**, over the cell of a slot. -/
def boxStart :
    HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
        tensorRight T ⟶
      markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  Functor.whiskerRight
      (eqToHom (congrArg HigherCat.representable.{0}
        (cellIndex_eq_cubeIndex (k + m + 2) :
          HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2))))
      (tensorRight T) ≫
    cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H

variable {H} {p : Fin (m + 2)}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L → Prop}
  (hP : (newMarking (baseMap 0 k (m + 2))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P)
  {C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight T ⟶ (birthMiddle p hP).toDiagram}
  (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
    (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight T) ≫ C ≫
      (birthMiddle p hP).ι)
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

include hstart in
/-- A start which bounds configurations in the middle lies there. -/
theorem boxStart_mem_birthMiddle
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
      tensorRight T).obj K).obj L) :
    (birthMiddle p hP).Mem (((boxStart H).app K).app L z) := by
  rw [boxStart, hstart]
  exact (((Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m)))
    (tensorRight T) ≫ C).app K).app L _).2

variable (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : T.obj l),
  ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem ((H.app (op (cubeIndex (k + m + 2)))).app l
    (ULift.up (𝟙 _), (SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app l u)))

include hlower in
/-- A start outside the earlier step is new. -/
theorem not_mem_unmarked_boxStart (L : SimplexCategoryᵒᵖ) (u : T.obj L) :
    ¬ (newMarking (baseMap 0 k (m + 2))
        (filtrationCondition k (m + 1) ((p : ℕ) + 1))).unmarked.Mem
      (((boxStart H).app (op (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))).app L
        (ULift.up (𝟙 _), u)) := by
  rw [unmarked_newMarking_filtrationCondition]
  exact fun h ↦ hlower L u ((eqToHom_app_id (cellIndex_eq_cubeIndex (k + m + 2) :
      HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2))
    (cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H) _ u).1 h)

variable {Q : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
  {B : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1)))}
  {St : ∀ {K : Fin (k + (m + 2)) → ℕ},
    TangMember (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))) K → Prop}
  (hform : ∀ (l : SimplexCategoryᵒᵖ) (y : (T ⊗ Δ[1] : SSet.{0}).obj l),
    (birthFormedSub (baseMap 0 k (m + 2)) p Q B).Mem
      ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
  (hstar : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (T ⊗ Δ[1])).obj d).obj l),
    ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down →
      (H.app d).app l z ∈ (memberwisePart St d).obj l)

include hform hstar in
/-- **Off its boundary the start is in the part at the births.** -/
theorem boxStart_mem_birthPart
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
      tensorRight T).obj K).obj L)
    (hz : ¬ IsOnBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) z.1.down) :
    ((boxStart H).app K).app L z ∈ (birthPart (baseMap 0 k (m + 2)) p Q B St K).obj L := by
  let z' := ((Functor.whiskerRight
    (eqToHom (congrArg HigherCat.representable.{0}
      (cellIndex_eq_cubeIndex (k + m + 2) :
        HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2))))
    (tensorRight T)).app K).app L z
  have hz' : ¬ IsOnBoundary (cubeIndex (k + m + 2)) z'.1.down :=
    fun h ↦ hz ((isOnBoundary_eqToHom (cellIndex_eq_cubeIndex (k + m + 2) :
      HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2)) z).1 h)
  exact app_mem_birthPart (k := k) (n := m + 1) (cellIndex_eq_cubeIndex (k + m + 2))
    H hform (((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀).app K).app L z') (hstar K _) hz'

variable {R : SSet.{0}}
  (r : ((birthPart (baseMap 0 k (m + 2)) p Q B St K ⊓
    newPart (isCentredStep_birthMiddle hP).mem_of_simplicial K :
      ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).Subcomplex) : SSet.{0}) ⟶ R)
  (ρ : T ⟶ R)
  (hread : ∀ (l : SimplexCategoryᵒᵖ)
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight T).obj K).obj l)
    (hz : ((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app K).app l z ∈
      (birthPart (baseMap 0 k (m + 2)) p Q B St K ⊓
        newPart (isCentredStep_birthMiddle hP).mem_of_simplicial K).obj l),
    r.app l ⟨_, hz⟩ = ρ.app l z.2)

include hread in
/-- **The leg at a slot**: a reading of the starts by a weak equivalence is one on the slot when
a chain of deformations of the new middle families from the identity ends there at starts. -/
theorem isWeakEquivalence_boxSlot_reading [SSet.KanComplex T] [SSet.KanComplex R]
    (hρ : Canon.IsWeakEquivalence ρ)
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K)
    {S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p Q B St K ⊓
      newPart (isCentredStep_birthMiddle hP).mem_of_simplicial K :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).Subcomplex) : SSet.{0})}
    {c : ℕ} (Φ : Fin (c + 1) → S.Stage)
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ 0).deform (fun _ ↦ 0) D) = S.toSimplex D)
    (hjoin : ∀ (i : Fin c) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Φ i.succ).deform (fun _ ↦ 0) D))
    (u : (partSlot ((isCentredStep_birthMiddle hP).middleSlot
        (birthPart (baseMap 0 k (m + 2)) p Q B St K)) t : SSet.{0}) ⟶ T)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L)
      (ht : (((isCentredStep_birthMiddle hP).middleSlot
          (birthPart (baseMap 0 k (m + 2)) p Q B St K)).app L (S.toSimplex D) :
        OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K) = t),
        (S.toSimplex ((Φ (Fin.last c)).deform (fun _ ↦ 1) D)).1 =
          (((isCentredStep_birthMiddle hP).startModel (birthPart (baseMap 0 k (m + 2)) p Q B St K)
            (boxStart H) (fun {_} z ↦ boxStart_mem_birthMiddle hP hstart z)
            (not_mem_unmarked_boxStart hlower)
            (fun {_} z ↦ boxStart_mem_birthPart hform hstar z) t).app L
            (u.app L ⟨S.toSimplex D, ht⟩)).1.1) :
    Canon.IsWeakEquivalence ((partSlot ((isCentredStep_birthMiddle hP).middleSlot
        (birthPart (baseMap 0 k (m + 2)) p Q B St K)) t).ι ≫ r) :=
  (isCentredStep_birthMiddle hP).isWeakEquivalence_middleSlot_reading_of_start_chain _
    (boxStart H) (fun {_} z ↦ boxStart_mem_birthMiddle hP hstart z)
    (not_mem_unmarked_boxStart hlower) (fun {_} z ↦ boxStart_mem_birthPart hform hstar z)
    r ρ hρ
    (fun l z hz ↦ (hread l
      (((Functor.whiskerRight (eqToHom (congrArg HigherCat.representable.{0}
        (cellIndex_eq_cubeIndex (k + m + 2) :
          HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2))))
        (tensorRight T)).app K).app l z) hz).trans
      (congrArg (ρ.app l) (eqToHom_app_snd (cellIndex_eq_cubeIndex (k + m + 2) :
        HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2)) z)))
    t Φ h₀ hjoin u hend

end TangleGeneral.Higher

end
