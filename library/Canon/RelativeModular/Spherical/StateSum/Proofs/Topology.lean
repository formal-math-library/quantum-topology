/-
Topology of the manifolds that carry H-triangulations.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Canon.RelativeModular.Spherical.HTriangulation
import Canon.TopManifold.ROrientation

/-!
# Manifolds with H-triangulations

An oriented C¹ 3-manifold has an orientation in homology, and conversely; the set of an
H-triangulation has a point.

## Main results

* `SpineCalculus.nonempty_rOrientation`, `SpineCalculus.nonempty_manifoldOrientation`
* `SpineCalculus.HTriangulation.nonempty_set`
-/

open TuraevViro
open scoped Manifold

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M]

section

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- An oriented C¹ 3-manifold is oriented in homology. -/
theorem nonempty_rOrientation (o : Manifold.Orientation (𝓡 3) M) :
    Nonempty (TopManifold.ROrientation ℤ 3 M) := by
  have h := Manifold.isOrientableB_iff_nonempty_rOrientation.1
    (⟨o⟩ : Manifold.IsOrientableB (𝓡 3) M)
  rwa [finrank_euclideanSpace_fin] at h

/-- An orientation in homology of a C¹ 3-manifold gives one of its tangent spaces. -/
theorem nonempty_manifoldOrientation (μ : TopManifold.ROrientation ℤ 3 M) :
    Nonempty (Manifold.Orientation (𝓡 3) M) := by
  refine (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)).2 ?_
  rw [finrank_euclideanSpace_fin]
  exact ⟨μ⟩

end

/-- The set of an H-triangulation of a nonempty space has a point. -/
theorem HTriangulation.nonempty_set [Nonempty M] {L : Set M} (H : HTriangulation M L) :
    L.Nonempty := by
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (H.tri.homeo.symm (Classical.arbitrary M))
  obtain ⟨e, he, hx⟩ := Set.nonempty_of_ncard_ne_zero (by
    rw [H.two_edges t 0 (simplexPoint H.quasiRegular t ⟨_, single_mem_stdSimplex ℝ 0⟩) rfl]
    norm_num)
  exact ⟨_, H.union_edges ▸ Set.mem_biUnion he hx⟩

end SpineCalculus
