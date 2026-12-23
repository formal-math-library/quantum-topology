/-
Morse functions that close up the handlebody of a framed link with dotted components.
-/
import Canon.Manifold.GenericMorsePath
import Canon.Published5.OpenHandlebody

/-!
# Closing functions

A closed 4-manifold drawn by a framed link with dotted components is the handlebody of the link
closed up by 3-handles and a 4-handle.  A Morse function shows this when one of its sublevel sets
is the interior of the handlebody, its critical points there are the 0-handle, the 1-handles and
the 2-handles, in this order, and the critical points above have index three, but for a single one
of index four.

## Main definitions

* `Published5.StandardDiagram.IsClosingFunction`: Morse functions that close up the handlebody.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Published5.StandardDiagram

variable (X : StandardDiagram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W]

/-- The function `f` on the closed oriented 4-manifold `(W, o)` **closes up the handlebody** above
the level `b`: it is a Morse function adapted to a handle decomposition of `W` that begins with the
handlebody, whose interior is exhibited in `W` by the maps `g` of the ball and `η j` of the
2-handles.  Critical points of larger index have larger values, and `{f < b}` is the interior of the
handlebody.  The critical points there are one point of index zero and one of index one for each
dot, all in the ball, and the centres of the 2-handles, of index two.  On a 2-handle `f` behaves as
`-‖u‖² + ‖v‖²`: it falls along the radii of the first factor and rises along those of the second.
All other critical points lie above `b`: besides points of index three there is one of index four.

Original citation: Milnor, Lectures on the h-Cobordism Theorem; Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Friedl, Algebraic
topology I-VI)
Convention: critical points of the same index may have different values; the points of index one are counted, not matched with the dots; there may be no point of index three. -/
structure IsClosingFunction [T2Space W] [CompactSpace W] [BoundarylessManifold I W]
    (o : Manifold.Orientation I W) (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin X.numHandles → ℂ × ℂ → W) (f : W → ℝ) (b : ℝ) : Prop where
  /-- The maps exhibit the interior of the handlebody. -/
  isHandlebodyEmbedding : X.IsHandlebodyEmbedding o g η
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- The function is a Morse function. -/
  nondegenerate : Manifold.AllCriticalPointsNondegenerate I f
  /-- The sublevel set is the interior of the handlebody. -/
  setOf_lt : {x | f x < b} = X.handlebodyImage g η
  /-- The handles come in the order of their indices. -/
  lt_of_index_lt : ∀ x y, Manifold.IsCriticalPoint I f x → Manifold.IsCriticalPoint I f y →
    Manifold.morseIndexB I f x < Manifold.morseIndexB I f y → f x < f y
  /-- The critical points of index three or four lie above the level. -/
  lt_of_three_le : ∀ x, Manifold.IsCriticalPoint I f x → 3 ≤ Manifold.morseIndexB I f x → b < f x
  /-- There is one 0-handle. -/
  encard_zero : {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 0}.encard = 1
  /-- There is one 1-handle for each dot. -/
  encard_one : {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 1}.encard =
    X.dotted.encard
  /-- The 0-handle and the 1-handles lie in the ball. -/
  mem_ball : ∀ x, Manifold.IsCriticalPoint I f x → Manifold.morseIndexB I f x ≤ 1 →
    ∃ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 ∧
      Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody ∧ g p = x
  /-- The critical points of index two are the centres of the 2-handles. -/
  setOf_two : {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 2} =
    Set.range fun j => η j (0, 0)
  /-- On each 2-handle the function falls along the radii of the first factor. -/
  strictAntiOn : ∀ (j : Fin X.numHandles) (u v : ℂ), ‖u‖ = 1 → ‖v‖ < 1 →
    StrictAntiOn (fun t : ℝ => f (η j (t * u, v))) (Set.Icc 0 1)
  /-- On each 2-handle the function rises along the radii of the second factor. -/
  strictMonoOn : ∀ (j : Fin X.numHandles) (u v : ℂ), ‖u‖ ≤ 1 → ‖v‖ = 1 →
    StrictMonoOn (fun t : ℝ => f (η j (u, t * v))) (Set.Ico 0 1)
  /-- There is one 4-handle. -/
  encard_four : {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 4}.encard = 1

end Published5.StandardDiagram

end
