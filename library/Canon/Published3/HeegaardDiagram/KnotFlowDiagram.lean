/-
Doubly pointed Heegaard diagrams read off from a Morse function that is compatible with a knot.
-/
import Canon.Published2.Morse.HeegaardFlow
import Canon.Published3.Dynamics.StableSet
import Mathlib.Analysis.Complex.Circle

/-!
# The Heegaard diagram of a Morse function that is compatible with a knot

A Morse function with one minimum and one maximum is compatible with a knot if the knot is the
union of two trajectories from the minimum to the maximum.  On the level between the critical points
of low and of high index the trajectories then cut out a doubly pointed Heegaard diagram of the
knot.

## Main definition

* `Published3.IsKnotFlowDiagram f v K α β w z`: the circles `α`, `β` and the points `w`, `z` are cut
  out on a level of the Morse function `f` by the trajectories of its gradient-like field `v`, two
  of which make up the knot `K`.
-/

open Manifold Set
open scoped Manifold ContDiff

namespace Published3

open Dynamics

/-- The circles `α`, `β` and the points `w`, `z` are the **doubly pointed Heegaard diagram** that a
self-indexing Morse function `f` and its gradient-like field `v` cut out for the knot `K` in a
closed three-manifold.  The function has one minimum and one maximum, and the diagram lies on its
level `3 / 2`.  The circles `α` are where this level meets the trajectories that come from the
critical points of index one, and the circles `β` are where it meets those that run to the critical
points of index two, one circle for each critical point.  The function is compatible with the knot:
the knot consists of the minimum, the maximum and two trajectories from one to the other, which meet
the level at `w` and `z`.

See more: ozsvath-szabo-genus-bounds p.5 ; ozsvath-szabo-knot-floer-rational-surgeries p.15
Convention: the function increases along the field, a gradient-like field that stands for the gradient in some metric, generic or not; the knot is a set of points, without direction; only the images of the circles count. -/
structure IsKnotFlowDiagram {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    {g : ℕ} (f : M → ℝ) (v : ∀ x : M, TangentSpace (𝓡 3) x) (K : Set M)
    (α β : Fin g → Circle → M) (w z : M) : Prop extends Published2.Morse.IsHeegaardFlow f v where
  /-- The circles `α` are cut out by the trajectories from the critical points of index one, the
  circles `β` by those to the critical points of index two. -/
  circles : ∃ (a : Fin g ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1})
    (b : Fin g ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 2}),
    ∀ i, range (α i) = {x | f x = 3 / 2} ∩ unstableSet v univ (a i) ∧
      range (β i) = {x | f x = 3 / 2} ∩ stableSet v univ (b i)
  /-- The knot consists of the minimum `p`, the maximum `q` and two trajectories from `p` to `q`. -/
  compatible : ∃ p q X, (IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0) ∧
    (IsCriticalPoint (𝓡 3) f q ∧ morseIndexB (𝓡 3) f q = 3) ∧ K = {p, q} ∪ X ∧
      IsMultiTrajectory v univ (fun _ : Fin 2 => p) (fun _ : Fin 2 => q) X
  /-- The knot meets the level at two points, the base points. -/
  inter_eq : w ≠ z ∧ K ∩ {x | f x = 3 / 2} = {w, z}

end Published3
