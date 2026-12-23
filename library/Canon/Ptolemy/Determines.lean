/-
The representation determined by a point of the Ptolemy variety.
-/
import Canon.Ptolemy.Decoration
import Canon.Ptolemy.ToManifold

/-!
# The representation of a point of the Ptolemy variety

For a triangulated collapsed manifold the complement of the vertices and the manifold differ only
by balls at interior vertices and at collapsed spheres that are no vertices, and by the boundary.
A generic decoration on the complement of the vertices therefore gives a representation of the
fundamental group of the manifold: the one that agrees with it on the loops that avoid the
vertices and the cone points. The Ptolemy coordinates of such decorations are the points of the
Ptolemy variety, and the representation, taken up to conjugation, is unipotent on the boundary.

## Main definitions

* `Ptolemy.Determines g h x₀ c ρ`: the representation `ρ` is in the class `ρ(c)` of the
  point `c`.
-/

noncomputable section

open Topology
open scoped Manifold

universe u v

namespace Ptolemy

open TetrahedralGluing

/-- The representation `ρ` of `π₁(M, x₀)` lies in the class `ρ(c)` of the assignment `c`: some
generic decoration on the complement of the vertices of the glued space has the Ptolemy
coordinates `c`, and `ρ` agrees with its representation on the loops that avoid the vertices and
the points over cone points, carried to `M` by `TetrahedralGluing.excludedMap` and to `x₀` by a
path. It is the relation that the correspondence of Ptolemy points with generically decorated
boundary-unipotent representations induces when the decoration is forgotten; for a finite ordered
triangulation of a compact connected manifold such a `ρ` is boundary-unipotent, whatever the
decoration.

See more: gtz-complex-volume-sl p.6
See more: gtz-complex-volume-sl p.15
See more: gtz-complex-volume-sl p.34
Convention: the map `ρ(c)` by its graph, for any `c` and gluing: its being a map is the theorem's claim. `ρ` is compared on loops missing vertices and cone points, `M(K)` and `M` differing by balls; up to conjugation (base point and path free). Equivariant cosets make it boundary-unipotent. -/
def Determines {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {τ : Type v} (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M) (x₀ : M) {n : ℕ}
    (c : τ → Index n → ℂ)
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ) : Prop :=
  let ι := g.excludedMap h
  let incl : C(↥(g.excludedPoints h)ᶜ, ↥(g.idealVerticesᶜ)) :=
    ⟨fun z => ⟨z.1, fun hz => z.2 (Or.inl hz)⟩, continuous_subtype_val.subtype_mk _⟩
  ∃ (z₀ : ↥(g.excludedPoints h)ᶜ) (γ : Path (ι z₀) x₀)
    (d : DecoratedRepresentation g (ContinuousMap.id ↥(g.idealVerticesᶜ)) (incl z₀) n),
    d.IsGeneric ∧ d.HasCoordinates c ∧
      ∀ p : FundamentalGroup ↥(g.excludedPoints h)ᶜ z₀,
        ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map ι z₀ p)) =
          d.rep (FundamentalGroup.map incl z₀ p)

end Ptolemy

end
