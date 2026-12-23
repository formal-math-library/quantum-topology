/-
Diagrams inside a loop and the shadows built on them.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopRegion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Diagram

/-!
# Diagrams inside a loop

A diagram without low segments whose projection lies in the region inside a loop and covers its
border has a shadow on the region in place of the rectangle, with no boundary below the top.

* `HandleCalculus.Shadow.IsLoopDiagram`: these diagrams.
* `HandleCalculus.Shadow.loopSpace`: their shadows.
-/

noncomputable section

open Set

namespace HandleCalculus.Shadow

/-- The region inside the loop, in `ℝ⁴`. -/
def loopPlate (c : Fin 7 → ℝ × ℝ) : Set (Fin 4 → ℝ) :=
  {y | planePos y ∈ loopRegion c ∧ y 2 = 0 ∧ y 3 = 0}

/-- The shadow on a diagram inside a loop. -/
def loopSpace (c : Fin 7 → ℝ × ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) :
    Set (Fin 4 → ℝ) :=
  loopPlate c ∪ ⋃ e ∈ S, pieceOver (liftedEdge e) (edgeTop e.2)

/-- The point of space over a lifted point, the height sheared by `g`. -/
def graphPoint (g : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : Fin 3 → ℝ :=
  ![p.1.1, p.1.2, p.2 + g p.1]

/-- A diagram without low segments inside the loop through `c`, covering the border. -/
structure IsLoopDiagram (σ ρ : ℝ) (c : Fin 7 → ℝ × ℝ)
    (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) : Prop where
  /-- It is a diagram. -/
  diagram : IsDiagram σ ρ S
  /-- The loop has its shape. -/
  shape : IsLoopShape c
  /-- The rectangle holds the loop. -/
  le_σ : 9 / 10 ≤ σ
  /-- The rectangle holds the loop. -/
  le_ρ : 9 / 10 ≤ ρ
  /-- All segments are high. -/
  high : ∀ e ∈ S, e.2 = true
  /-- A segment runs along the loop, or inside it. -/
  cover : ∀ e ∈ S, (∃ k : Fin 6, k ≠ 0 ∧
      segment ℝ e.1.1.1 e.1.2.1 ⊆ segment ℝ (c k.castSucc) (c k.succ)) ∨
    segment ℝ e.1.1.1 e.1.2.1 ⊆ interior (loopRegion c)
  /-- The projection covers the border. -/
  border : ∀ k : Fin 6, k ≠ 0 →
    segment ℝ (c k.castSucc) (c k.succ) ⊆ ⋃ e ∈ S, segment ℝ e.1.1.1 e.1.2.1
  /-- Where the loop crosses itself two strands lie over each other. -/
  crossing : ∀ q ∈ segment ℝ (c 1) (c 2), q ∈ segment ℝ (c 5) (c 6) →
    ∃ p p' : (ℝ × ℝ) × ℝ, p ≠ p' ∧ p.1 = q ∧ p'.1 = q ∧
      (dirsAt S p).Nonempty ∧ (dirsAt S p').Nonempty

variable {σ ρ : ℝ} {c : Fin 7 → ℝ × ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}

/-- The shadow, pointwise. -/
theorem mem_loopSpace_iff {y : Fin 4 → ℝ} :
    y ∈ loopSpace c S ↔ y ∈ loopPlate c ∨
      ∃ e ∈ S, y ∈ pieceOver (liftedEdge e) (edgeTop e.2) := by
  simp [loopSpace]

/-- The loop lies in the region. -/
theorem IsLoopShape.segment_subset (hc : IsLoopShape c) {k : Fin 6} (hk : k ≠ 0) :
    segment ℝ (c k.castSucc) (c k.succ) ⊆ loopRegion c := by
  refine closure_openSegment (𝕜 := ℝ) (c k.castSucc) (c k.succ) ▸
    closure_minimal (fun p hp => (hc.border hk hp).1) (isClosed_loopRegion c)

/-- The projection lies in the region. -/
theorem IsLoopDiagram.segment_subset (h : IsLoopDiagram σ ρ c S) {e} (he : e ∈ S) :
    segment ℝ e.1.1.1 e.1.2.1 ⊆ loopRegion c := by
  rcases h.cover e he with ⟨k, hk, hsub⟩ | hsub
  · exact hsub.trans (h.shape.segment_subset hk)
  · exact hsub.trans interior_subset

end HandleCalculus.Shadow
