/-
Pointed Heegaard diagrams read off from self-indexing Morse functions.
-/
import Canon.Export.Manifold.PseudoGradient
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Published3.Dynamics.StableSet

/-!
# The Heegaard diagram of a Morse function

A self-indexing Morse function `f` on a closed three-manifold cuts it along the level `3 / 2` into
two handlebodies.  The flow of a gradient-like field carries one circle of the level to each
critical point of index one, and another circle to each critical point of index two.  With
basepoints these circles are a pointed Heegaard diagram of the manifold.

## Main definitions

* `Published3.HeegaardDiagram.IsMorseDiagram f X g k α β w`: the pointed Heegaard diagram
  `(α, β, w)` is read off from `f` and `X`.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace Published3.HeegaardDiagram

open Dynamics

/-- The circles `α`, `β` and the basepoints `w` are a *pointed Heegaard diagram of the self-indexing
Morse function `f` and its gradient-like field `X`* on the three-manifold `M`, of genus `g` with `k`
basepoints.

Its Heegaard surface is the level `3 / 2` of `f`, and its handlebodies are the two parts of `M` on
which `f` is at most `3 / 2` and at least `3 / 2`.  The circles `α` are the circles on the surface
that flow down to the critical points of index one, and the circles `β` are those that flow up to
the critical points of index two, one circle for each critical point.  There are `k` critical points
of index zero and `k` of index three.

See more: sarkar-wang-algorithm-heegaard-floer p.2 ; sarkar-wang-algorithm-heegaard-floer p.3
Convention: the function increases along the field, so the circles `α` come from the points of index one; the field is in normal form in a Morse chart at each critical point; basepoints, transversality and discs as in `IsPointedHeegaardDiagram`; only the images of the circles count; no orientation enters. -/
structure IsMorseDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (f : M → ℝ)
    (X : ∀ q : M, TangentSpace (𝓡 3) q) (g k : ℕ) (α β : Fin (g + k - 1) → Circle → M)
    (w : Fin k → M) : Prop where
  /-- The field is gradient-like for the Morse function. -/
  isPseudoGradient : Export.Manifold.IsPseudoGradient 3 f X
  /-- The function is self-indexing. -/
  eq_morseIndex : ∀ p, IsCriticalPoint (𝓡 3) f p → f p = morseIndexB (𝓡 3) f p
  /-- There are `k` critical points of index zero. -/
  ncard_zero : {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0}.ncard = k
  /-- There are `k` critical points of index three. -/
  ncard_three : {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 3}.ncard = k
  /-- The circles and basepoints are a pointed Heegaard diagram on the splitting of `M` along the
  level `3 / 2`. -/
  isPointed : Manifold3.IsPointedHeegaardDiagram g k {q | f q ≤ 3 / 2} {q | 3 / 2 ≤ f q} α β w
  /-- The circles `α` are where the surface meets the trajectories that come from the critical
  points of index one. -/
  lower : ∃ a : Fin (g + k - 1) ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1},
    ∀ i, range (α i) = {q | f q = 3 / 2} ∩ unstableSet X univ (a i)
  /-- The circles `β` are where the surface meets the trajectories that run to the critical points
  of index two. -/
  upper : ∃ b : Fin (g + k - 1) ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 2},
    ∀ j, range (β j) = {q | f q = 3 / 2} ∩ stableSet X univ (b j)

end Published3.HeegaardDiagram
