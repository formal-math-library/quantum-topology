import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Heegaard splittings

`standardHandlebody g` is a fixed model in `ℝ³` of the handlebody of genus `g`, and a
`HeegaardSplitting M g` cuts a space `M` into two closed pieces, each homeomorphic to that
model, which meet exactly in their boundary surfaces.
-/

noncomputable section

open Set Topology

/-- The model handlebody of genus `g` in `ℝ³`: the closed unit ball without `g` open vertical
tunnels, the `k`-th tunnel being the set `(x₀ - cₖ)² + x₁² < (1/(2g))²` around the axis
`x₀ = cₖ = (2k+1)/g - 1`, `x₁ = 0`, for `k = 0, …, g - 1`. The tunnels are pairwise disjoint and
run through the ball away from its rim, so the set is a thickening of a disc with `g` holes; for
`g = 0` it is the closed ball, for `g = 1` a solid torus.

See more: sarkar-wang-algorithm-heegaard-floer p.2
See more: korinman-stated-skein-survey p.39
Convention: one subset of `ℝ³` is fixed as the model; a handlebody of genus `g` is any space homeomorphic to it, and its boundary surface is the frontier of the model in `ℝ³` -/
def standardHandlebody (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ ≤ 1 ∧ ∀ k : Fin g, (1 / (2 * g : ℝ)) ^ 2 ≤ (x 0 - ((2 * k + 1) / g - 1)) ^ 2 + x 1 ^ 2}

/-- A Heegaard splitting of genus `g` of a topological space `M`: two subsets `inner` and
`outer` that cover `M`, each with a homeomorphism onto the model handlebody of genus `g`, such
that a point of either piece lies in the other piece exactly when its image lies on the boundary
surface of the model. Thus the two handlebodies meet exactly in their common boundary surface
`inner ∩ outer`, and both pieces are closed in `M`.

See more: sarkar-wang-algorithm-heegaard-floer p.2
See more: korinman-stated-skein-survey p.39
Convention: `M` may be any topological space, and the two pieces with their homeomorphisms onto the model are data; the source's case is a closed connected orientable 3-manifold, where the pieces are automatically closed -/
structure HeegaardSplitting (M : Type*) [TopologicalSpace M] (g : ℕ) where
  /-- The first handlebody. -/
  inner : Set M
  /-- The second handlebody. -/
  outer : Set M
  /-- The two handlebodies cover the space. -/
  union_eq : inner ∪ outer = univ
  /-- The first piece is a handlebody of genus `g`. -/
  innerHomeo : inner ≃ₜ standardHandlebody g
  /-- The second piece is a handlebody of genus `g`. -/
  outerHomeo : outer ≃ₜ standardHandlebody g
  /-- The points of the first piece that lie in the second are those on its boundary surface. -/
  mem_outer_iff : ∀ x : inner,
    (x : M) ∈ outer ↔ (innerHomeo x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (standardHandlebody g)
  /-- The points of the second piece that lie in the first are those on its boundary surface. -/
  mem_inner_iff : ∀ x : outer,
    (x : M) ∈ inner ↔ (outerHomeo x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (standardHandlebody g)
  /-- The first piece is closed. -/
  isClosed_inner : IsClosed inner
  /-- The second piece is closed. -/
  isClosed_outer : IsClosed outer
