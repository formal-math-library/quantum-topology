/-
Flatly embedded discs in a 4-manifold and the framings they induce on their boundaries.
-/
import Canon.Manifold.ImmersedSurface

/-!
# Flat discs and framed boundaries

A flat disc in a 4-manifold `M` is a topological embedding of `D × ℝ²` onto an open subset of
`M` sending exactly the product of the circle and `ℝ²` to the boundary: a locally flat disc
together with a normal bundle.  Two tubular neighbourhoods of a closed curve in the boundary
induce the same framing when their pushoffs are homotopic in every punctured neighbourhood of
the curve.  A flat disc has the framed boundary of an immersed disc when it has the same
boundary curve and induces the framing of the normal thickenings of that disc.

## Main definitions

* `TopManifold.IsFlatDiscEmbedding e`: `e` is a flat disc.
* `TopManifold.InduceSameFramingIn B φ ψ`: two thickenings of a curve in `B` induce one framing.
* `TopManifold.HasFramedBoundaryOf e f`: the flat disc `e` has the framed boundary of `f`.
-/

open Set Filter
open scoped Manifold Topology ContDiff

noncomputable section

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- `e` is a flat disc with a trivialised normal bundle: an open embedding of `D × ℝ²` in the
4-manifold `M` under which exactly the points over the circle go to the boundary of `M`.  The
disc is the image of `D × 0`, a locally flat proper submanifold, the image of `D × ℝ²` is an
open tubular neighbourhood of it, and the fibres are those of the normal bundle.

See more: fnop-foundations-four-manifolds p.37
Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Friedl, Nagel, Orson, Powell, A survey of the foundations of four-manifold theory in
the topological category, arXiv:1910.07372, Definitions 6.14–6.16)
Convention: the internal linear bundle over the disc is given by a trivialisation, which exists as a disc is contractible; extendability, which makes it a normal vector bundle, is not asked: shrinking the fibres gives it. -/
structure IsFlatDiscEmbedding
    (e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → M) :
    Prop where
  /-- It is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding e
  /-- Exactly the points over the circle go to the boundary. -/
  mem_boundary_iff : ∀ p, e p ∈ (𝓡∂ 4).boundary M ↔ ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1

section Framing

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]

/-- Two parametrised tubular neighbourhoods `φ`, `ψ` of one closed curve `s ↦ φ s 0` in the
subspace `B` induce the same framing on it: they have the same core `K`, and for every
neighbourhood `U` of `K` and every small nonzero vector `v` the pushoffs `s ↦ φ s v` and
`s ↦ ψ s v` are homotopic through maps into `(U ∩ B) \ K`.

See more: standard textbooks
Convention: meant for a closed curve in a 3-manifold `B`, where the framing is the number of turns of a pushoff about the curve; the orientations of the two fibre planes play no part. -/
def InduceSameFramingIn (B : Set Y) (φ ψ : S → EuclideanSpace ℝ (Fin 2) → Y) : Prop :=
  (∀ s, φ s 0 = ψ s 0) ∧
    ∀ U : Set Y, IsOpen U → range (fun s => φ s 0) ⊆ U →
      ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∃ H : C(S × unitInterval, Y),
        (∀ s, H (s, 0) = φ s v ∧ H (s, 1) = ψ s v) ∧
          ∀ p, H p ∈ (U ∩ B) \ range (fun s => φ s 0)

end Framing

/-- The flat disc `e` has the same framed boundary as the disc `f`, immersed smoothly for the
smooth structure of the manifold with boundary `M`: the two agree on the circle, `f` has a normal
thickening, and over the circle `e` induces in the boundary of `M` the same framing as every
normal thickening of `f`.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Theorem A, last paragraph)
Convention: the boundaries are compared as parametrised curves, and the framing induced by an immersed disc is the restriction of its normal bundle. -/
def HasFramedBoundaryOf [IsManifold (𝓡∂ 4) ∞ M]
    (e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → M)
    (f : EuclideanSpace ℝ (Fin 2) → M) : Prop :=
  (∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e (⟨s, Metric.sphere_subset_closedBall s.2⟩, 0) = f s) ∧
    (∃ F, Manifold.IsNormalThickening f F) ∧
      ∀ F, Manifold.IsNormalThickening f F →
        InduceSameFramingIn ((𝓡∂ 4).boundary M)
          (fun (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) v => F (s, v))
          (fun s v => e (⟨s, Metric.sphere_subset_closedBall s.2⟩, v))

end TopManifold
