import Canon.TangleGeneral.Higher.Proofs.Models.Forget
import Canon.Tangle.Higher.Evaluation

/-!
# The empty tangles and the framed point among the marked tangles

A constant mark makes every framed tangle a marked one, and forgetting the marks gives it back.
The empty tangles have no points and the framed point is flat in the directions of space, so its
height has no critical point.  With any constant mark both lie in the first step of the filtration
by the index, as the bottom of the generators of every dimension.

## Main definitions

* `TangleGeneral.Continuous.constMark v`: the framed tangles with a constant mark.
* `TangleGeneral.Higher.regularAttachedPoint v`: the empty tangles with the framed point
  attached, among the marked tangles without critical points.

## Main results

* `TangleGeneral.Continuous.constMark_forgetMarks`: forgetting the marks gives the tangles back.
-/

open CategoryTheory Simplicial Opposite Limits Set Canon.Bordism HigherCat HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Local (Sub)
open scoped Topology

noncomputable section

namespace TangleGeneral.Continuous

variable (k n : ℕ) {V : Type} [TopologicalSpace V]

/-- The framed tangles with a constant mark. -/
def constMark (v : V) : Tang 0 k n ⟶ markedTangles (baseMap 0 k n) V :=
  ofTang 0 k n ≫ insertValue (baseMap 0 k n) v

/-- Forgetting a constant mark gives the tangles back. -/
theorem constMark_forgetMarks (v : V) : constMark k n v ≫ forgetMarks k n V = 𝟙 _ := by
  rw [constMark, forgetMarks, Category.assoc, ← Category.assoc (insertValue _ v),
    insertValue_forgetValue, Category.id_comp]
  exact (Labels.tangIso 0 k n).inv_hom_id

end TangleGeneral.Continuous

namespace TangleGeneral.Higher

open TangleGeneral.Continuous

variable {k n : ℕ}

/-- **A chart in a set flat in the directions of space has no critical point of the height.** -/
theorem fderiv_last_ne_zero_of_flat {w : Mark k n}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame w.2.1 f)
    {S : Set (Canon.Bordism.Ambient (n + 1))} (hS : ∀ y ∈ S, ∀ j, j < k → y.1 j = 0)
    {x : Canon.Bordism.Ambient (n + 1)} {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart S x f c) : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 ≠ 0 := by
  intro hcrit
  have hfst : ∀ i j, (f i).1 j = 0 := fun i j ↦ by
    rcases lt_or_ge j k with hj | hj
    · have h := hc.fderiv_fst j (Pi.single i 1)
      rw [Filter.EventuallyEq.fderiv_eq (hc.eventually_mem.mono fun ξ hξ ↦ hS _ hξ j hj)] at h
      simpa [Pi.single_apply] using h.symm
    · exact hf.eq_zero i j hj
  have hlast : ∀ i, (f i).2 (Fin.last n) = 0 := fun i ↦ by
    have h := congrFun (hc.fderiv_snd (Pi.single i 1)) (Fin.last n)
    rw [fderiv_pi fun j ↦ differentiableAt_pi.1
      (hc.contDiffAt_snd.differentiableAt (by simp)) j] at h
    simpa [hcrit, Pi.single_apply, Finset.sum_apply, ite_apply] using h.symm
  have hind : LinearIndependent ℝ fun i ↦ (f i).2 ∘ Fin.castSucc := by
    refine Fintype.linearIndependent_iff.2 fun a ha i ↦
      (Fintype.linearIndependent_iff.1 hf.linearIndependent a ?_ i)
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp [Prod.fst_sum, hfst]
    · induction j using Fin.lastCases with
      | last => simp [Prod.snd_sum, hlast]
      | cast j => simpa [Prod.snd_sum] using congrFun ha j
  exact absurd hind.fintype_card_le_finrank (by simp)

variable (v : Mark k n)

/-- The empty tangles meet every condition. -/
theorem empty_constMark_mem {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (I : ((IntN (k + (n + 1))).obj K).obj l) :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((Tang.empty 0 k (n + 1) ≫ constMark k (n + 1) v).app K).app l I) :=
  fun _ _ _ hz ↦ absurd ((isTangFamily_simplexMembers _).mem_union hz)
    fun he ↦ (mem_union_stableTuple.1 he).2.elim

/-- The framed point has no critical point of the height. -/
theorem point_constMark_mem :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app _).app _ (Tang.point 0 k (n + 1))) := by
  intro s e z _ f hf c hc hcrit
  refine absurd hcrit (fderiv_last_ne_zero_of_flat hf ?_ hc)
  rintro _ ⟨y, hy, rfl⟩ j hj
  rw [prependTimesEquiv_fst, dif_pos hj]
  have h := (mem_union_stableTuple.1 hy).2
  obtain ⟨-, h₂, -⟩ := h
  exact h₂ ⟨j, hj⟩

variable (k n)

/-- The empty tangles with the framed point attached, among the marked tangles without critical
points of the height. -/
def regularAttachedPoint :
    pushout (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
        representable.desc (Tang.pointIntervals k (n + 1)))
      (representableBoundaryι (cellIndex (k + (n + 1)) k)) ⟶
      (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).toDiagram :=
  pushout.desc (Sub.lift (Tang.empty 0 k (n + 1) ≫ constMark k (n + 1) v) _ (empty_constMark_mem v))
    (representable.desc
      (C := (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).toDiagram)
      ⟨((constMark k (n + 1) v).app _).app _ (Tang.point 0 k (n + 1)), point_constMark_mem v⟩)
    ((cancel_mono (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).ι).1 (by
      rw [Category.assoc, Category.assoc, Sub.lift_ι]
      refine (congrArg (· ≫ constMark k (n + 1) v)
        (Tang.cellBoundary_point 0 k (n + 1))).symm.trans ?_
      rfl))

end TangleGeneral.Higher
