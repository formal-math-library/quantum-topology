import Canon.Port.Crosscut
import Mathlib.Analysis.Convex.Segment

/-!
# Straightening crosscuts of the disc: statement
-/

noncomputable section

open Set Metric

namespace Port

/-- Finitely many crosscuts of the closed unit disc, whose interiors are pairwise disjoint and
whose pairs of ends are pairwise different, are straightened by one homeomorphism of the disc
onto itself: it carries, for each of them, the open chord between the ends onto the interior of
the crosscut.

Catalogue: qt-thm-w-port-exists-straighten-crosscuts -/
theorem exists_straighten_discCrosscuts {n : ℕ} (γ : Fin n → ℝ → ℂ)
    (hγ : ∀ i, IsDiscCrosscut (γ i))
    (hinterior : Pairwise fun i j ↦ Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1))
    (hends : Pairwise fun i j ↦ ({γ i 0, γ i 1} : Set ℂ) ≠ {γ j 0, γ j 1}) :
    ∃ G : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ∀ i,
      Subtype.val '' (G '' (Subtype.val ⁻¹' openSegment ℝ (γ i 0) (γ i 1))) = γ i '' Ioo 0 1 :=
  sorry

end Port
