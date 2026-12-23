/-
Product neighbourhoods of properly embedded discs in a 3-manifold, and cutting along the discs.
-/
import Canon.Manifold3.CutAlongSurface
import Canon.Manifold3.EssentialDisc

/-!
# Cutting a 3-manifold along discs

Let `X` be a 3-manifold with boundary. A properly embedded disc of `X` has a product neighbourhood
`D² × [-1, 1]`, a slab, which meets the boundary of `X` in `∂D² × [-1, 1]`. Cutting `X` along
finitely many disjoint discs takes the open slabs `D² × (-1, 1)` away. A handlebody is cut into
balls by a suitable family of discs, and one gets it back from a ball by gluing discs of the
boundary sphere in pairs.

## Main definitions

* `Published2.DiscSlabs.IsSlabSystem h`: the maps `h i` are product neighbourhoods of disjoint
  properly embedded discs.
* `Published2.DiscSlabs.cut h`: the manifold cut along these discs.
* `Published2.DiscSlabs.IsComplete h`: these are meridian discs, and cutting along them leaves
  balls.
* `Published2.DiscSlabs.IsCutBall D π`: the map `π` from the ball cuts the manifold along the discs
  `D i`.
-/

open Set Topology Metric

namespace Published2.DiscSlabs

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The maps `h i` are **product neighbourhoods of disjoint properly embedded discs** in the
3-manifold `X`: finitely many embeddings of `D² × [-1, 1]` with pairwise disjoint images, each of
which meets the boundary of `X` exactly in `∂D² × [-1, 1]`. The discs are the middle levels
`D² × {0}`.

See more: friedl-vidussi-twisted-alexander-fibered p.15 ; hass-lagarias-pippenger-complexity p.9
Convention: the boundary of `X` is its boundary as a topological 3-manifold; the slabs are topological embeddings, and `X` may be any topological space, the images of the open slabs being open in `X` when it is a 3-manifold. -/
structure IsSlabSystem (h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) : Prop where
  /-- There are finitely many slabs. -/
  finite : Finite ι
  /-- Each slab is embedded. -/
  isEmbedding : ∀ i, IsEmbedding (h i)
  /-- Different slabs are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (h i)) (range (h j))
  /-- Each slab meets the boundary in its side. -/
  preimage_boundary : ∀ i, h i ⁻¹' TopManifold.boundary 3 X = {p | ‖(p.1 : ℂ)‖ = 1}

/-- The 3-manifold `X` **cut along discs** with the product neighbourhoods `h i`: what is left of
`X` on taking away the open product neighbourhoods `D² × (-1, 1)`.

See more: friedl-vidussi-twisted-alexander-fibered p.15
Convention: the source cuts along a connected surface; here the surface is the union of the discs. The cut manifold is a subset of `X`, and contains the two ends `D² × {-1}` and `D² × {1}` of each slab. -/
def cut (h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) : Set X :=
  (⋃ i, h i '' {p | |(p.2 : ℝ)| < 1})ᶜ

/-- The discs with the product neighbourhoods `h i` form a **complete system of meridian discs**:
they are essential, so that none of their boundary circles bounds a disc in the boundary of the
3-manifold `X`, and cutting `X` along them leaves a union of closed 3-balls.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.3
Convention: `X` need not be connected, and with no disc it is a union of balls itself. -/
def IsComplete (h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) : Prop :=
  IsSlabSystem h ∧ (∀ i, Manifold3.IsEssentialDisc (h i '' {p | (p.2 : ℝ) = 0})) ∧ ∀ x ∈ cut h,
    Nonempty (connectedComponentIn (cut h) x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The map `π` presents the handlebody `X` as a **ball with discs of its boundary glued in pairs**:
it exhibits the closed 3-ball as `X` cut along the disjoint properly embedded discs `D i`, so it is
one-to-one over the rest of `X`, and over each disc `D i` lie two discs of the boundary sphere.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.3
Convention: the discs are a complete system of meridian discs whose complement is connected, as many as the genus of the handlebody. -/
def IsCutBall [Finite ι] (D : ι → Set X)
    (π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X) : Prop :=
  (∀ i, Manifold3.IsProperDisc (D i)) ∧ Pairwise (Function.onFun Disjoint D) ∧
    Manifold3.IsCutAlongSurface (⋃ i, D i) π

end Published2.DiscSlabs
