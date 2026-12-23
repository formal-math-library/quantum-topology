/-
The image of a boundary of ribbon diagrams under a map of surfaces: the action on objects of
the functor of skein categories induced by an embedding, as in Cooke, Excision of skein
categories and factorisation homology, Remark 1.6.
-/
import Canon.RibbonGraph.Surface.Boundary

/-!
# Images of boundaries under embeddings of surfaces

An embedding of surfaces moves the finite sets of framed, coloured and directed points of the
first surface, the objects of its skein category, to such sets of the second: each point is
moved by the embedding and its framing by the differential. This is the action on objects of
the functor of skein categories that the embedding induces.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.map`: the image of a boundary over a surface under a map of the
  surface that is injective with injective differentials.
-/

open Set Bundle TopologicalSpace
open scoped Manifold

universe u

namespace RibbonGraphB

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The image of the boundary `A` over the surface `U` under a map `f` of surfaces that sends
`U` into the surface `V`: the set of the images of the framed, coloured and directed points of
`A`. The point at the position `x`, framed by the tangent vector `ξ` at `x`, goes to the point
at the position `f x` framed by the image of `ξ` under the differential of `f` at `x`; its
colour and its direction are kept.

The map `f` is injective on `U` and has an injective differential at each point of `U`, so that
the image points have distinct positions and non-zero framings. For an embedding of surfaces
this is the action on objects of the functor of skein categories that the embedding induces,
`RibbonGraphB.SkeinCat.induced`.

See more: standard textbooks
Convention: surfaces are open subsets `U`, `V` of manifolds modelled on the plane and `f` is a map of these manifolds; the image of a set of framed points uses only that `f` is injective with injective differentials on `U`. -/
def SurfaceBoundary.map {U : Opens M} (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N)
    (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C where
  pts := (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2)) '' A.pts
  finite := A.finite.image _
  mem_surface := by
    rintro _ ⟨a, ha, rfl⟩
    exact hV _ (A.mem_surface a ha)
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact (map_ne_zero_iff _ (hd _ (A.mem_surface a ha))).2 (A.framing_ne_zero a ha)
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have e : a.1.proj = b.1.proj := hinj (A.mem_surface a ha) (A.mem_surface b hb) h
    rw [A.position_injective a ha b hb e]

end RibbonGraphB
