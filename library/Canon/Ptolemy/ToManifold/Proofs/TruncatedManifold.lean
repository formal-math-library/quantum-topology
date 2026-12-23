/-
A manifold whose collapse is triangulated is glued from the truncated tetrahedra.
-/
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.TruncatedInterior
import Canon.Lemmas.Ptolemy.InteriorEquivalence

/-!
# The manifold glued from truncated tetrahedra is the given one

Let a gluing of tetrahedra be the space got from a compact 3-manifold by collapsing each boundary
component, the vertices being the cone points.  Then the truncated tetrahedra are glued to this
manifold, and off any neighbourhood of the truncation triangles the map from the complement of the
vertices is such a gluing.

## Main results

* `FurtherNotions.ToManifold.toManifold_eq_iff`: the map from the complement of the vertices lifts the
  homeomorphism with the collapsed manifold, and it is the only lift.
* `FurtherNotions.ToManifold.exists_homeomorph_eq_toManifold`
-/

noncomputable section

open Set
open scoped Manifold

namespace FurtherNotions.ToManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  [T2Space M] {τ : Type} [Finite τ] (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

omit [Finite τ] in
/-- **The complement of the vertices is the interior by `h`.**  A point goes to the only point of
the manifold that the collapse takes to its image under `h`. -/
theorem toManifold_eq_iff (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M)
    (z : ↥g.idealVerticesᶜ) (x : M) :
    (g.toManifold h hv : C(↥g.idealVerticesᶜ, M)) z = x ↔
      (Quot.mk _ x : BoundaryCollapse M) = h z := by
  have hz := g.mk_complementMap h hv.ge z
  refine ⟨fun e => e ▸ hz, fun e => ?_⟩
  have hx : x ∉ (𝓡∂ 3).boundary M := fun hx => g.notMem_conePoints h hv.ge z ⟨x, hx, e⟩
  have h' := congrArg BoundaryCollapse.interiorLift (hz.trans e.symm)
  rw [BoundaryCollapse.interiorLift_mk hx, BoundaryCollapse.interiorLift_mk
    (g.notMem_boundary_complementMap h hv.ge z)] at h'
  exact Option.some_inj.1 h'

/-- **`M = M(K)`.**  If a gluing of tetrahedra is a compact manifold with each boundary component
collapsed, the vertices being the cone points, the truncated tetrahedra are glued to the manifold.
The homeomorphism may be taken to agree with the map from the complement of the vertices on any
given closed set off the truncation triangles. -/
theorem exists_homeomorph_eq_toManifold
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) {C : Set g.truncatedSpace}
    (hC : IsClosed C) (hCV : ∀ p ∈ C, g.collapseTriangles p ∉ g.idealVertices) :
    ∃ φ : g.truncatedSpace ≃ₜ M, ∀ p hp,
      φ p = (g.toManifold h hv : C(↥g.idealVerticesᶜ, M)) ⟨g.collapseTriangles p, hCV p hp⟩ := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hb : (𝓡∂ 3).interior M \ {x | h.symm (Quot.mk _ x : BoundaryCollapse M) ∈ g.idealVertices} =
      (TopManifold.boundary 3 M)ᶜ := by
    rw [TopManifold.boundary_eq_modelBoundary, (𝓡∂ 3).compl_boundary, sdiff_eq_left]
    refine Set.disjoint_left.2 fun x hx hxv => ?_
    rw [← (𝓡∂ 3).compl_boundary] at hx
    exact hx (BoundaryCollapse.preimage_conePoints.subset
      (hv.subset ⟨_, hxv, h.apply_symm_apply _⟩))
  exact exists_homeomorph_truncatedSpace g .of_chartedSpace
    ((g.vertexComplementHomeo h hv.ge).trans (Homeomorph.setCongr hb)) hC hCV

end FurtherNotions.ToManifold
