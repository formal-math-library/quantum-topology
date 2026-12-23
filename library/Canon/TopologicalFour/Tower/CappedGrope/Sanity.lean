import Canon.TopologicalFour.Tower.CappedGrope
import Canon.TopologicalFour.Tower.FramedPiece.Sanity

/-!
# Tests for capped gropes

The standard handle is a capped grope of height zero, every stage of a capped grope is nonempty,
and the pieces above a piece of genus `g` are `2 g` in number.
-/

noncomputable section

namespace TopologicalFour.CappedGropeSanity

open scoped Manifold ContDiff
open Set Metric
open Manifold (ClosedBall)
open FramedPieceSanity

/-- The handle alone has no plumbings. -/
def handlePlumbing : Plumbing fun _ : Unit => standardHandle.tube where
  count := 0
  sheet k := k.elim0
  chart k := k.elim0
  isOpenEmbedding_chart k := k.elim0
  contMDiff_chart k := k.elim0
  injective_mfderiv_chart k := k.elim0
  disjoint_chart := fun p => p.1.elim0
  tube_eq k := k.elim0
  eq_or_plumbed := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ - - h
    exact Or.inl (congrArg (Sigma.mk ()) (standardHandle_injective h))

/-- Example: the standard handle is a capped grope of height zero. -/
def handleGrope : CappedGrope (ClosedBall 4) 0 where
  Index _ := Unit
  finite_index _ := inferInstance
  nonempty_index := inferInstance
  piece _ _ := standardHandle
  genus_pos j := j.elim0
  genus_cap _ := rfl
  child j := j.elim0
  isAttachedAlong j := j.elim0
  preimage_boundary _ := standardHandle_preimage_boundary
  disjoint_boundary p hp := absurd (Fin.eq_zero p.1) hp
  injOn_tube j := j.elim0
  disjoint_block p q _ h := absurd ⟨Fin.eq_zero p.1, Fin.eq_zero q.1⟩ h
  plumbing := handlePlumbing

/-- The handle grope has no body and is attached along the part of its tube over the boundary
circle. -/
theorem handleGrope_body :
    handleGrope.body = ∅ ∧ handleGrope.attachingRegion = standardHandle.attachingRegion ∧
      handleGrope.thickening = standardHandle.block := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    simp [GropeStages.body, GropeStages.attachingRegion, GropeStages.thickening, handleGrope]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The pieces attached to a piece of genus `g` are `2 g` in number. -/
theorem card_children {n : ℕ} (G : GropeStages M n) (j : Fin n) (i : G.Index j.castSucc) :
    Nat.card {c // ((G.child j).symm c).1 = i} = 2 * (G.piece j.castSucc i).genus := by
  rw [Nat.card_congr ((G.child j).symm.subtypeEquivOfSubtype (p := fun x => x.1 = i) |>.trans
    (Equiv.sigmaSubtype i))]
  simp [mul_comm]

/-- Every stage is nonempty. -/
theorem nonempty_stage {n : ℕ} (G : GropeStages M n) (j : Fin (n + 1)) :
    Nonempty (G.Index j) := by
  induction j using Fin.induction with
  | zero => exact G.nonempty_index
  | succ j hj =>
    obtain ⟨i⟩ := hj
    exact ⟨G.child j ⟨i, ⟨0, G.genus_pos j i⟩, false⟩⟩

/-- The body lies in the thickening. -/
theorem body_subset {n : ℕ} (G : GropeStages M n) : G.body ⊆ G.thickening :=
  iUnion₂_subset fun j i => subset_iUnion₂_of_subset j.castSucc i subset_rfl

/-- A piece meets the piece below it in its attaching region only. -/
theorem child_inter {n : ℕ} (G : GropeStages M n) (j : Fin n)
    (c : Σ i, Fin (G.piece j.castSucc i).genus × Bool) :
    (G.piece j.succ (G.child j c)).block ∩ (G.piece j.castSucc c.1).block =
      (G.piece j.succ (G.child j c)).attachingRegion :=
  (G.isAttachedAlong j c).block_inter

end TopologicalFour.CappedGropeSanity

end
