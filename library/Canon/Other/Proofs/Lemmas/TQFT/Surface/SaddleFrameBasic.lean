import Canon.Other.Proofs.Lemmas.TQFT.Surface.SaddleArcs
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SegmentMatching
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ThinFrame

/-!
# Frames of thin slabs around a saddle

Around a saddle, in coordinates in which the function is its value plus `u² - v²`, the product of
the frame runs beside two arcs of its one-manifold, one crossing the window above the saddle and
one below, both positively parametrised.

## Main definitions

* `SaddleFrame B L η`: a frame of a thin slab with its two arcs.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {r : ℝ}

/-- A frame of the thin slab of half-width `η` around a saddle `u² - v²` in a square of half-side
`r = 10 a`, with two arcs of the one-manifold: the inner part is their middles, over `2 a ≤ |u|`
the product follows the levels over them, and it meets the window nowhere else. -/
structure SaddleFrame (B : CriticalBox W f r 1 (-1)) (L : ClosedOrientedManifold 1) (η : ℝ)
    extends ThinFrame B L η where
  /-- The arcs, above for the sign `1` and below for `-1`. -/
  arc : ℝ → ℝ → L.carrier
  /-- The slab is thin. -/
  thin : 0 < η ∧ η < (r / 10) ^ 2
  /-- They are positive arcs. -/
  isSegment : ∀ e : ℝ, e = 1 ∨ e = -1 → IsSegment L (9 / 2 * (r / 10)) (arc e)
  /-- The two arcs are disjoint. -/
  disjoint : Disjoint (arc 1 '' Ioo (-(9 / 2 * (r / 10))) (9 / 2 * (r / 10)))
    (arc (-1) '' Ioo (-(9 / 2 * (r / 10))) (9 / 2 * (r / 10)))
  /-- The inner part consists of the middles of the arcs. -/
  inner_eq : inner = arc 1 '' Icc (-(2 * (r / 10))) (2 * (r / 10)) ∪
    arc (-1) '' Icc (-(2 * (r / 10))) (2 * (r / 10))
  /-- Beside the middles the product follows the levels. -/
  toFun_arc : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ u : ℝ, 2 * (r / 10) < |u| → |u| ≤ 7 / 2 * (r / 10) →
    ∀ s ∈ Ioo (-η) η, toFun (arc e u, s) = B.chart (saddleArc (r / 10) 0 e (u, s))
  /-- Elsewhere the product does not meet the window. -/
  mem_window : ∀ q ∈ slabWindow r, ∀ p ∈ innerᶜ ×ˢ Ioo (-η) η, toFun p = B.chart q →
    ∃ e u : ℝ, (e = 1 ∨ e = -1) ∧ |u| < 3 * (r / 10) ∧ p.1 = arc e u ∧
      q = saddleArc (r / 10) 0 e (u, p.2)

end Canon.TQFT
