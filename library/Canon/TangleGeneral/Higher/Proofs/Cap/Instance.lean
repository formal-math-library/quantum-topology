import Canon.TangleGeneral.Higher.Proofs.Cap.Attached
import Canon.TangleGeneral.Higher.Proofs.Cap.TurnValue
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Members.Centre

/-!
# The caps among the marked tangles

The bowls with a constant mark map the cell of caps into the class with one lowest horizontal
point, and the parameters of caps are read by a weak equivalence.  So when the new families of
each slot are read in the turns by weak equivalences, the first step is the tangles without
critical points with the caps attached, and the marked tangles give generators.

## Main results

* `TangleGeneral.Higher.capMap_mem_oneMinimumSub`: the caps lie in the class.
* `TangleGeneral.Higher.isAttached_markedPart`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous (constMark stableTuple)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (cellWith cellBoundaryWith cellBoundaryWithι slotPart
  OffBoundary IsAttached attachingMap HasOneExtremum IsHorizontalIn)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet k n : SSet.{0}).obj L)

/-- The lengths of the cell are not zero. -/
theorem capLengths_ne_zero (i : Fin (k + (n + 1))) : capLengths k n i ≠ 0 := by
  simp [capLengths_eq]

/-- The horizontal points of a bowl are the origins, at which the height is least. -/
theorem hasOneExtremum_capMember (s : ExtSimplex L.unop.len) :
    HasOneExtremum (k := k + n) 1
      ((stableTuple (capMember x).toPBordSimplex).toFamily.member s) := by
  have horigin : ∀ e, IsHorizontalIn (k := k + n)
      ((stableTuple (capMember x).toPBordSimplex).toFamily.member s) e → e = (0, 0) := by
    intro e he
    obtain ⟨he0, hmem, hh⟩ :=
      (isHorizontalIn_stableTuple_iff (k := k + n) (capMember x).toPBordSimplex s).1 he
    have h := congrArg (fun p : HorizontalPoint (capMember x) ↦ p.1.1.1)
      (Member.eq_bowlOrigin (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
        (frameTurn_zero x.1) (frameTurn_one x.1) (fun i ↦ (capLengths_eq i).le) capLengths_ne_zero
        (horizontalPointOf (capMember x) e.2 s ⟨hmem, hh⟩))
    have h' : (((0 : Fin 0 → ℝ), e.2) : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)) = 0 :=
      (euclid 0 (k + (n + 1))).injective
        ((show euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), e.2) = 0 from h).trans (map_zero _).symm)
    exact Prod.ext he0 (congrArg Prod.snd h' :)
  intro z hz e he
  obtain rfl := horigin z hz.1
  refine ⟨horigin e, ?_⟩
  obtain ⟨he0, hmem⟩ := (mem_part_stableTuple_iff (capMember x).toPBordSimplex s).1 he
  obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hmem
  rw [one_mul, one_mul]
  show (0 : ℝ) ≤ e.2 (Fin.last (k + n))
  rw [show e.2 = _ from hτ]
  refine le_of_le_of_eq ?_ (Member.sheet_path_last _ _).symm
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

variable (v : Mark k n) {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ}
  (z : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L)

/-- **The caps lie in the class with one lowest horizontal point.** -/
theorem capMap_mem_oneMinimumSub :
    (oneMinimumSub (baseMap 0 k (n + 1))).Mem (((capMap v).app K).app L z) := by
  have h0 : (oneMinimumSub (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app (op (cellIndex (k + n + 1) (k + n + 1)))).app L
        (capMember (k := k) (n := n) z.2)) :=
    ⟨Member.bowlTangle_constMark_mem (k := k) (n := n)
      (d := op (cellIndex (k + n + 1) (k + n + 1))) (L := L) (contDiff_frameDir z.2) _
      (injective_frameTurn _) (frameTurn_zero _) (frameTurn_one _) (fun i ↦ (capLengths_eq i).le) v,
      hasOneExtremum_capMember z.2⟩
  have h := (oneMinimumSub (baseMap 0 k (n + 1))).mem_app z.1.down.op h0
  convert h using 1
  have e := congrArg (fun t ↦ NatTrans.app t L) ((constMark k (n + 1) v).naturality z.1.down.op)
  exact ConcreteCategory.congr_hom e (capMember z.2)

/-- **The caps are attached at the first step**, when the new families of each slot are read in
the turns of planes by weak equivalences. -/
theorem isAttached_markedPart (v : Mark k n)
    (hr : ∀ (K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (cellIndex (k + n + 1) (k + n + 1)) K),
      Canon.IsWeakEquivalence
        ((slotPart (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).mem_of_simplicial
          (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).slotMap t).ι ≫
          (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).reading (capTurnValue k n) K)) :
    IsAttached (cellBoundaryWithι (k + n) (smoothFrameSet k n : SSet.{0}))
      (attachingMap (capMap v) fun z ↦ capMap_mem_zero_iff v z :
        cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶ (markedPart k n 0).toDiagram)
      (Sub.lift (capMap v) (markedPart k n 1) fun z ↦ capMap_mem v z)
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1))) := by
  let h := isCentredStep_oneMinimumSub (k := k) (n := n) (baseMap 0 k (n + 1))
  have hρ := isWeakEquivalence_cellReading_capMap v h fun z ↦ capMap_mem_oneMinimumSub v z
  have hA := IsCentredStep.isAttached_index_zero (k := k) (n := n) h
    (markedSub_filtrationCondition_zero (baseMap 0 k (n + 1)))
    (monotone_markedPart (Nat.zero_le 1)) (oneMinimumSub_le (π := baseMap 0 k (n + 1)))
    (isLocal_oneMinimumSub_le (baseMap 0 k (n + 1))) (capMap v)
    (fun z ↦ capMap_mem_oneMinimumSub v z) (capMap_not_mem_unmarked v) _ hρ
    (h.reading (capTurnValue k n)) hr
    fun _ _ z hz ↦ h.reading_app_cell (capTurnValue k n) (capMap v)
      (fun z ↦ capMap_mem_oneMinimumSub v z) (capMap_not_mem_unmarked v) z hz
  exact hA

end TangleGeneral.Higher
