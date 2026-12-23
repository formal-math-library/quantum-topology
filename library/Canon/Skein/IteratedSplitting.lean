/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.QuantumTrace.Gluing
import Canon.Skein.Splitting

/-!
# The triangular decomposition as a chain of splitting maps

A triangulated surface is obtained from a disjoint union of triangles by gluing pairs of their
edges, one pair at a time.  Each gluing of a pair of boundary edges has a splitting map, from
the stated skein algebra of the glued surface to that of the surface before the gluing, and for
a disjoint union of triangles the stated skein algebra is the tensor product of the stated skein
algebras of the triangles.  Performing the splitting maps one after the other, once for each
glued pair, gives the triangular decomposition of the stated skein algebra of the surface.

## Main definitions

* `Skein.IsIteratedSplitting τ lam ρ`: the homomorphism `ρ`, from the stated skein algebra of a
  surface with the ideal triangulation `lam` to the tensor power over the faces of the stated
  skein algebra of the triangle `τ`, is obtained by performing splitting maps successively, one
  for each glued pair of edges.
-/

open scoped Manifold ContDiff TensorProduct

universe u v t w

namespace Skein

open Surface Surface.IdealTriangulation

/-- The homomorphism of algebras `ρ` is the *triangular decomposition* of the stated skein
algebra of the surface `S` for its ideal triangulation `lam`, obtained by *performing splitting
maps successively*, one for each pair of edges of triangles that is glued in `S`.  Here `(D, τ)`
is an ideal triangle, a surface with an ideal triangulation that has one face and three edges,
and `ρ` goes from the stated skein algebra of `S` to the tensor product over `R`, indexed by the
faces of `lam`, of copies of the stated skein algebra of `D`.  The homomorphisms with this
property are given by two rules.

* No pair of edges is glued: `lam` and `τ` are smooth and compatible with the orientations
  (`Surface.IdealTriangulation.IsSmooth`) and no two sides of faces of `lam` carry the same edge,
  so that `S` is a disjoint union of triangles.  Then `ρ` is the identification of the stated
  skein algebra of a disjoint union with the tensor product of those of the pieces: if the family
  `T₀` of stated tangles of the triangle consists of the parts of the stated tangle `K` in the
  faces, read on the triangle through the characteristic maps `χ f : D → S` of the faces
  (`Surface.IdealTriangulation.IsFaceMapFamily`, `Skein.IsTriangularDecomposition.lifts`), then
  `ρ` sends the class of `K` to the tensor product of the classes of the `T₀ f`.
* One more pair of edges is glued: `(S, lam)` is obtained from a triangulated surface
  `(S₁, lam₁)` by gluing two of its boundary edges to each other
  (`Surface.IdealTriangulation.SelfGluing`), by a smooth map `S₁ → S` that preserves the
  orientations, `lam` being smooth.  Let `θ` be the splitting map of this gluing: the
  homomorphism from the stated skein algebra of `S` to that of `S₁` which sends the class of
  every stated tangle that is vertically transverse to the glued edge
  (`Skein.StatedTangle.IsVerticallyTransverse`) to the sum of the classes of its lifts to `S₁`
  (`Skein.IsSplittingHom.lifts`), one for each choice of states at the points where the tangle
  crosses the edge.  If `ρ₁` has the property for `lam₁`, then so does `ρ₁ ∘ θ` for `lam`, the
  faces of `lam` being those of `lam₁`.

See more: korinman-stated-skein-survey p.8
See more: le-triangular p.3
Convention: θ_Δ is the map `ρ` with this property: the splitting maps of the glued pairs composed in some order; that it exists, is unique (independent of the order) and injective are theorems, not built in; faces are read on one ideal triangle, so ⊗ is a tensor power; sums over lifts are finite `finsum`s. -/
inductive IsIteratedSplitting {D : Type u} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o' : Manifold.Orientation (𝓡∂ 2) D} (τ : IdealTriangulation D Unit (Fin 3))
    {R : Type w} [CommRing R] {r : Rˣ} :
    ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t},
      IdealTriangulation S F E →
      (StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r) → Prop
  /-- No pair of edges is glued: the identification for a disjoint union of triangles. -/
  | disjoint {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
      (lam : IdealTriangulation S F E)
      (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r) (χ : F → D → S)
      (hlam : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o')
      (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
      (hχ : lam.IsFaceMapFamily τ χ)
      (hρ : ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D),
        T₀ ∈ IsTriangularDecomposition.lifts χ K →
        ρ (StatedSkein.mk o R r K) =
          PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f)) :
      IsIteratedSplitting τ lam ρ
  /-- One more pair of edges is glued: the splitting map of the gluing comes first. -/
  | glue {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
      {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t}
      (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E)
      (G : SelfGluing lam₁ lam) (θ : StatedSkein o R r →ₐ[R] StatedSkein o₁ R r)
      (ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F₁, StatedSkein o' R r)
      (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r)
      (hlam : lam.IsSmooth (𝓡∂ 2) o) (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
      (hG' : o₁.Preserves o G.map)
      (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
        θ (StatedSkein.mk o R r K) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁)
      (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁)
      (hρ : ∀ x, PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
        (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x)) :
      IsIteratedSplitting τ lam ρ

end Skein
