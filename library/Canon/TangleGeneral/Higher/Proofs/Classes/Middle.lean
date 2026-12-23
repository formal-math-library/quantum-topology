import Canon.TangleGeneral.Continuous.Proofs.Marked.Model
import Canon.TangleGeneral.Higher.Proofs.Classes.Open

/-!
# The middle of a step of marked tangles

The middle of the step of index `j` allows what the step `j` allows and the Morse points of index
`j`, so it is an open class of marked points between the steps `j` and `j + 1`: the births of the
indices `j - 1` and `j` are not allowed yet.

## Main definitions

* `TangleGeneral.Higher.middleCondition k n j`: the middle of a step.

## Main results

* `TangleGeneral.Higher.isBeforeBirths_iff`: old data or Morse data of the new index.
* `TangleGeneral.Higher.isOpenCondition_middleCondition`: it is an open class.
-/

open Set Canon.Bordism CobordismGeneral HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {j : ℕ}

/-- The middle of a step allows the earlier data and the Morse data of the new index. -/
theorem isBeforeBirths_iff {J : CriticalData (n + 1)} :
    J.IsBeforeBirths j ↔ J.IsInFiltration j ∨ J.IsMorse j := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, hi, hm⟩ | ⟨i, hi, hb⟩)
    · rcases hi.eq_or_lt with rfl | hlt
      · exact Or.inr hm
      · cases j with
        | zero => exact absurd hlt (Nat.not_lt_zero i)
        | succ j => exact Or.inl ⟨j, rfl, Or.inl ⟨i, Nat.lt_succ_iff.1 hlt, hm⟩⟩
    · cases j with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ j => exact Or.inl ⟨j, rfl, Or.inr ⟨i, Nat.succ_lt_succ_iff.1 hi, hb⟩⟩
  · rintro (⟨i, rfl, h⟩ | h)
    · exact h.isBeforeBirths
    · exact Or.inl ⟨j, le_rfl, h⟩

/-- A positive factor of the height keeps Morse data. -/
theorem isScaleInvariant_isMorse (i : ℕ) :
    IsScaleInvariant fun J : CriticalData (n + 1) ↦ J.IsMorse i := by
  rintro J J' c hc hH - hL ⟨h, P, hP, hpos, hind⟩
  exact ⟨h, P, ⟨hP.idempotent, hP.symm, hP.finrank_range,
    fun u w ↦ ⟨by rw [hH, (hP.orth u w).1, mul_zero], by rw [hH, (hP.orth u w).2, mul_zero]⟩,
    fun u hu ↦ by rw [hH]; exact mul_neg_of_pos_of_neg hc (hP.neg u hu)⟩,
    fun u h₁ h₂ ↦ by rw [hH]; exact mul_pos hc (hpos u h₁ h₂), hL ▸ hind⟩

/-- A positive factor of the height keeps the middle of a step. -/
theorem isScaleInvariant_isBeforeBirths (j : ℕ) :
    IsScaleInvariant fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths j :=
  fun J J' c hc hH hC hL h ↦ isBeforeBirths_iff.2 <| (isBeforeBirths_iff.1 h).imp
    (isScaleInvariant_isInFiltration j J J' c hc hH hC hL)
    (isScaleInvariant_isMorse j J J' c hc hH hC hL)

/-- **The middle of a step:** the data allowed before and the Morse data of index `j`. -/
def middleCondition (k n j : ℕ) : Continuous.MarkCondition k (n + 1) (Mark k n) :=
  classCondition k (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths j)
    (isScaleInvariant_isBeforeBirths j)

/-- The middle is an open class in every continuous family. -/
theorem isOpenCondition_middleCondition (k n j : ℕ) :
    (middleCondition k n j).IsOpenCondition :=
  fun _P _ _S hS _u hu ↦
    isOpen_setOf_hasFrameData (Generation.isOpenCondition_isBeforeBirths j) hS hu

variable {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
  {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}

/-- The middle allows what the step allows. -/
theorem good_middleCondition_of_filtrationCondition
    (h : (filtrationCondition k n j).Good U e w) : (middleCondition k n j).Good U e w :=
  HasFrameData.mono (fun _ hJ ↦ isBeforeBirths_iff.2 (Or.inl hJ)) h

end TangleGeneral.Higher
