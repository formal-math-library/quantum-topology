import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkSlot
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotFrames
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TopStages

/-!
# The stages of straightening in a meet at the top index

In the slots of the middle of a meet at the top index let saddle graphs be over the tangent
planes at the centres.  Whether a mark fits them there depends on nothing else.  So all marks
move straight to the one at the centre, which stays, and every stage is a family of the slot.

## Main definitions

* `TangleGeneral.Higher.topMarkAct`: the marks moved to those at the centres.
* `TangleGeneral.Higher.topMarkMoves`: **the stages in the slot.**

## Main results

* `TangleGeneral.Higher.isTopMark_topCentreMark`: the marks at the centres fit the frames.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The line from a mark to itself is constant. -/
theorem lineMark_self {n : ℕ} (w : Mark k n) (t : ℝ) : lineMark w w t = w := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_) <;>
    simp [lineMark, ← add_smul]

namespace SaddleGraph

variable {j l : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ} {Γ : SaddleGraph k n j l}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  {P : Γ.StraightPath} {ξ : Progress l} {I : ∀ i, IntSimplex (K i) l}

/-- **The mark of a stage at a centre** is the moved one of the family. -/
theorem mark_stagedLabel_centre (h : Γ.IsLift σ.toPBordSimplex ρ near)
    (hs : ∀ s v, ((Γ.staged P ξ).point v s, s) ∈ boxFamily I → ‖(1 - ξ.step 1 s) • v‖ < ρ s)
    (act : C(ExtSimplex l × V, V)) (p : (Γ.staged P ξ).toGraph.Points I)
    (hp : (fun i ↦ p.1.1 (Sum.inr i)) = (Γ.staged P ξ).centre p.1.2) :
    (stagedLabel P ξ h hs act p).1.1.2 = act (p.1.2,
      (σ.label ⟨(euclidVectorL _ (Γ.centre p.1.2), p.1.2),
        euclidVectorL_mem_fibre (IsLift.centre_mem Γ h p.1.2)⟩).1.1.2) := by
  refine (mark_stagedLabel _ _ _ _ _ p).trans (congrArg act (Prod.ext rfl ?_))
  refine congrArg (fun x : PathSpace (markProj π V) ↦ x.1.1.2) (σ.label_congr (Prod.ext ?_ rfl))
  show euclidVectorL _ (Γ.point ((1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p) p.1.2) =
    euclidVectorL _ (Γ.centre p.1.2)
  have e0 : Γ.stagedCoord P ξ p = 0 := by
    rw [stagedCoord, hp]
    exact coord_centre _
  rw [e0, smul_zero, point_zero]

end SaddleGraph

section Slot

variable {g : ℕ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a : Finset ℕ}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2))}
  {hle : ∀ {U e v}, (filtrationCondition k (n + 1) (n + 2)).Good U e v →
    (middleMeet k (n + 1) g (n + 2) a).Good U e v}
  {J : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 2)) (k + (n + 2))) J}

  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle (n + 2) t} (S : SlotSaddles q)

/-- The simplices with rates and saddle graphs over a slot of the top index. -/
abbrev topSlotRates : SSet.{0} :=
  topRates S (Nat.lt_succ_self (n + 1)) le_rfl

variable {S} {L L' : SimplexCategoryᵒᵖ} (u : (topSlotRates S).obj L)

/-- The marks at the centres. -/
abbrev topCentreMark : C(ExtSimplex L.unop.len, Mark k (n + 1)) :=
  slotMark h₀ hle le_rfl t (q.app L (topBase u))

/-- They pull back. -/
theorem topCentreMark_map (f : L ⟶ L') :
    topCentreMark ((topSlotRates S).map f u) = (topCentreMark u).comp
      ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩ := by
  have hy : topBase ((topSlotRates S).map f u) = Y.map f (topBase u) :=
    NatTrans.naturality_apply (topForget S (Nat.lt_succ_self (n + 1)) le_rfl) f u
  rw [topCentreMark, hy, NatTrans.naturality_apply q f (topBase u), slotMark_map]

/-- It is the value of the label at the centre. -/
theorem mark_label_topCentre (s : ExtSimplex L.unop.len)
    (hm : euclidVectorL _ ((S.graph (topBase u)).centre s) ∈ fibre (topFamily u).M s) :
    ((topFamily u).label ⟨(euclidVectorL _ ((S.graph (topBase u)).centre s), s), hm⟩).1.1.2 =
      topCentreMark u s := by
  refine congrArg (fun x : PathSpace (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))) ↦ x.1.1.2)
    ((topFamily u).label_congr (Prod.ext ?_ rfl))
  show euclidVectorL _ ((S.graph (topBase u)).centre s) = euclid 0 (k + (n + 2))
    ((0 : Fin 0 → ℝ), morseCentre h₀ hle (n + 2) (q.app L (topBase u)).1 s)
  rw [← congrFun (S.centre_eq (topBase u)) s]
  exact (euclid_zero_eq_euclidVectorL _).symm

variable (hflat : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L) s, (S.graph y).restSlope 0 s = 0)

include hflat in
/-- **The marks at the centres fit the frames of the graphs.** -/
theorem isTopMark_topCentreMark (s : ExtSimplex L.unop.len) :
    IsTopMark (fun i : a ↦ g i) (topCentreMark u s) ((S.graph (topBase u)).frame s) := by
  have h := SaddleGraph.isTopMark_slotMark t (q.app L (topBase u)) (S.graph (topBase u))
    (S.isLift (topBase u)) (S.centre_eq (topBase u)) s
  rwa [hflat, add_zero] at h

variable (ξ : Progress L.unop.len)

/-- **How the marks move**: straight to the ones at the centres. -/
def topMarkAct : C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)) :=
  ⟨fun q ↦ lineMark q.2 (topCentreMark u q.1) (ξ.step 4 q.1),
    continuous_lineMark continuous_snd ((topCentreMark u).continuous.comp continuous_fst)
      ((ExtSimplex.IsSmooth.continuous (ξ.smooth 4)).comp continuous_fst)⟩

/-- At the end all marks are those at the centres. -/
theorem topMarkAct_upTo_five (s : ExtSimplex L.unop.len) (x : Mark k (n + 1)) :
    topMarkAct u (Progress.upTo L.unop.len 5) (s, x) = topCentreMark u s :=
  lineMark_of_one_le _ _ (by simp [Progress.upTo])

include hflat in
/-- At the centres the stages do not tilt. -/
theorem restSlope_zero_topStage (s : ExtSimplex L.unop.len) :
    ((S.graph (topBase u)).staged
      ((topPaths S (Nat.lt_succ_self (n + 1))).path (topBase u)) ξ).restSlope 0 s = 0 := by
  rw [SaddleGraph.restSlope_staged]
  show (1 - _) • (S.graph (topBase u)).restSlope 0 s = 0
  rw [hflat, smul_zero]

variable (S) in
/-- **The moves of the marks keep the stages in the slot.** -/
def topMarkMoves : TopMoves (S := S) (Nat.lt_succ_self (n + 1)) le_rfl where
  act _ u ξ := topMarkAct u ξ
  act_map L L' f u ξ s x := by
    show lineMark x (topCentreMark ((topSlotRates S).map f u) s)
        ((ξ.spatial f.unop.toOrderHom).step 4 s) =
      lineMark x (topCentreMark u (ExtSimplex.map f.unop.toOrderHom s))
        (ξ.step 4 (ExtSimplex.map f.unop.toOrderHom s))
    rw [topCentreMark_map]
    rfl
  act_upTo_zero _ u s x := lineMark_of_nonpos _ _ (by simp [Progress.upTo])
  mem _ u ξ := SaddleGraph.labelled_mem_morseChartSub_top (K := J) _
    ((isThin_topStage u ξ).isPlacedIn_top (Nat.lt_succ_self (n + 1))) _
    (SaddleGraph.toSubmodule_stagedLabel _ ξ _ _ _)
    ((isThin_topStage u ξ).isCentredFamily_top (Nat.lt_succ_self (n + 1)))
    (fun p hp ↦ by
        rw [SaddleGraph.mark_stagedLabel_centre _ _ _ p hp, mark_label_topCentre,
          restSlope_zero_topStage u hflat ξ, add_zero,
          show topMarkAct u ξ (p.1.2, topCentreMark u p.1.2) = topCentreMark u p.1.2 from
            lineMark_self _ _]
        exact isTopMark_topCentreMark u hflat p.1.2)
  isPoint _ u ξ s :=
    ⟨(IsCentredFamily.isPoint_iff
        ((isThin_topStage u ξ).isCentredFamily_top (Nat.lt_succ_self (n + 1))) _ s).2 rfl,
      SaddleGraph.isBadAt_centre_of_isTopMark (K := J) _
        ((isThin_topStage u ξ).isPlacedIn_top (Nat.lt_succ_self (n + 1))) _
        (SaddleGraph.toSubmodule_stagedLabel _ ξ _ _ _)
        ((isThin_topStage u ξ).isCentredFamily_top (Nat.lt_succ_self (n + 1)))
        (fun p hp ↦ by
        rw [SaddleGraph.mark_stagedLabel_centre _ _ _ p hp, mark_label_topCentre,
          restSlope_zero_topStage u hflat ξ, add_zero,
          show topMarkAct u ξ (p.1.2, topCentreMark u p.1.2) = topCentreMark u p.1.2 from
            lineMark_self _ _]
        exact isTopMark_topCentreMark u hflat p.1.2) s⟩

end Slot

end TangleGeneral.Higher

end
