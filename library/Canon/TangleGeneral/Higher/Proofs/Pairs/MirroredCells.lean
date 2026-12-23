import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models

/-!
# The mirrored configurations of births among the marked tangles

The critical points of the cubic of the second chirality at time zero are a Morse point of the
index of the axis and one of the next index.  So with a constant mark which reads the rows the
mirrored configurations over the parameters of planes onto the rows lie in the step two above the
axis.

## Main definitions

* `TangleGeneral.Higher.mirroredBirthCells`: **the mirrored configurations as maps into the step.**

## Main results

* `TangleGeneral.Higher.mirrorConfigurationTang_mem`: membership.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle HigherCat
open CobordismGeneral.Generation (cubePairIndex cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Generation (faceIntervals mirrorGrid chirality)
open TangleGeneral.Continuous (constMark markedSub)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- **The cubic of the second chirality has no degenerate critical point at time zero.** -/
theorem deriv_deriv_mirroredProfile_ne_zero {l : ℕ} (σ : Fin (l + 1) → ℝ) {X : ℝ}
    (hd : deriv (fun t ↦ pairAxisProfile false (fun _ ↦ 0) (t, σ)) X = 0) :
    deriv (deriv fun t ↦ pairAxisProfile false (fun _ ↦ 0) (t, σ)) X ≠ 0 := by
  have e : (fun t ↦ pairAxisProfile false (fun _ ↦ 0) (t, σ)) = fun t ↦ pairProfile 0 (-t) := by
    funext t
    simp [pairAxisProfile, chirality]
  have e' : deriv (fun t ↦ pairProfile 0 (-t)) = fun t ↦ -deriv (pairProfile 0) (-t) := by
    funext t
    exact deriv_comp_neg (f := pairProfile 0) (x := t)
  rw [e, e'] at hd ⊢
  rw [deriv.fun_neg, deriv_comp_neg (f := deriv (pairProfile 0)), neg_neg,
    CobordismGeneral.Generation.deriv_deriv_pairProfile]
  rcases CobordismLow.Sites.pairProfile_zero_critical (neg_eq_zero.1 hd) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h] <;> norm_num

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))

/-- **The mirrored configurations lie in the step two above the axis**, with a mark which reads
the rows. -/
theorem mirrorConfigurationTang_mem (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)} (hv : ReadsRows p v)
    {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 2)).Mem
      (((mirrorConfigurationTang ι ≫ constMark k (n + 2) v).app K).app L z) :=
  Member.IsFlatBirth.tangle_constMark_mem_filtration (isFlatBirth_pairFamily ι false z.2)
    (contDiff_pairAxisProfile false contDiff_const) (isPairPlaced_mirrorGrid z.1.1.unop z.1.2) hp
    hv _ fun s _ hd _ ↦
      (lt_or_gt_of_ne (deriv_deriv_mirroredProfile_ne_zero s.1 hd)).imp (fun h ↦ ⟨h, le_rfl⟩)
        fun h ↦ Or.inl ⟨h, Nat.le_succ _⟩

/-- **The mirrored configurations of births as maps into the step.** -/
def mirroredBirthCells (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)} (hv : ReadsRows p v) :
    (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram :=
  Local.Sub.lift (mirrorConfigurationTang ι ≫ constMark k (n + 2) v) _
    (mirrorConfigurationTang_mem ι hp hv)

/-- They are the configurations with the mark. -/
theorem mirroredBirthCells_ι (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)} (hv : ReadsRows p v) :
    mirroredBirthCells ι hp hv ≫ (markedPart k (n + 1) ((p : ℕ) + 2)).ι =
      mirrorConfigurationTang ι ≫ constMark k (n + 2) v :=
  rfl

end TangleGeneral.Higher

end
