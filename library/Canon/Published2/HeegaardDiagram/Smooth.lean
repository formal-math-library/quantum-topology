import Canon.Manifold3.HeegaardCode
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth Heegaard diagrams

`Manifold3.IsPointedHeegaardDiagram` is the notion of a pointed Heegaard diagram in the topological
category.  Here the surface and the circles are smooth and the circles of the two kinds cross
transversally.

## Main definitions

* `Published2.HeegaardDiagram.IsSmoothDiagram o g k H₁ H₂ α β w`: a smooth Heegaard diagram with `k`
  basepoints of the oriented three-manifold `(M, o)`.
-/

open scoped Manifold ContDiff

namespace Published2.HeegaardDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A *smooth multi-pointed Heegaard diagram* `(Σ, α, β, w)` *of the oriented three-manifold*
`(M, o)`: the surface `Σ = H₁ ∩ H₂` of genus `g` is smooth and divides `M` into the handlebodies
`H₁` and `H₂`; on it lie `g + k - 1` smooth lower circles `α i`, `g + k - 1` smooth upper circles
`β j` and `k` basepoints, which form a pointed diagram; and a lower and an upper circle cross
transversally at each of their common points.

The surface is smooth if each of its points has coordinates in which it is the plane of height `0`,
with `H₁` below and `H₂` above.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.33 ; sarkar-wang-algorithm-heegaard-floer p.2
Convention: any number `k ≥ 1` of basepoints; the surface is oriented as the boundary of the handlebody of the lower circles; the handlebodies are handlebodies up to homeomorphism, which in dimension three is the same as up to diffeomorphism. -/
structure IsSmoothDiagram (o : Manifold.Orientation (𝓡 3) M) (g k : ℕ) (H₁ H₂ : Set M)
    (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M) : Prop where
  /-- The data form a pointed Heegaard diagram. -/
  isPointed : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w
  /-- The surface is smooth. -/
  exists_chart : ∀ p ∈ H₁ ∩ H₂, ∃ ψ : EuclideanSpace ℝ (Fin 3) → M,
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Function.Injective ψ ∧ ψ 0 = p ∧
      (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2
  /-- The lower circles are smooth. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)
  /-- The upper circles are smooth. -/
  upper_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)
  /-- A lower and an upper circle cross transversally at every common point. -/
  exists_crossing : ∀ (i j : Fin (g + k - 1)) (s t : Circle), α i s = β j t →
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε

end Published2.HeegaardDiagram
