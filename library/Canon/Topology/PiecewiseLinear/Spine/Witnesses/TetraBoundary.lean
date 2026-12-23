/-
The boundary of a tetrahedron as a surface.
-/
import Canon.Lemmas.Topology.SpineModels.TetraBoundary
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron.Sanity
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpecialHomeomorph

/-!
# The boundary of a tetrahedron as a surface

The boundary of a tetrahedron is homeomorphic to the 2-sphere, so it is a simple polyhedron and
not a special one.

This file contains lemmas.
-/

noncomputable section

open Set Topology Geometry

namespace SpineModels

/-- The boundary of a tetrahedron is simple and not special. -/
theorem simple_not_special_tetraBoundary :
    IsSimpleSpine (realise tetraBoundary).space ∧
      ¬IsSpecialPolyhedron (realise tetraBoundary).space := by
  obtain ⟨⟨hne, hc, ht, hk⟩, hns⟩ := SpecialPolyhedron.Sanity.sphere_not_special
  refine ⟨⟨hne.map tetraBoundaryHomeomorph.symm, tetraBoundaryHomeomorph.symm.compactSpace,
    inferInstance, fun y => ?_⟩,
    fun h => hns (SpinePointKinds.isSpecialPolyhedron_of_homeomorph
      tetraBoundaryHomeomorph.symm h)⟩
  have k := fun {m : Set (Fin 3 → ℝ)} (hm : SpinePointKinds.IsConeModel m) =>
    (SpinePointKinds.kind_openEmbedding_iff tetraBoundaryHomeomorph.isOpenEmbedding hm y).1
  exact (hk (tetraBoundaryHomeomorph y)).imp (k SpinePointKinds.isConeModel_disc)
    (Or.imp (k TetrahedralCone.isConeModel_tripleLine) (k TetrahedralCone.isConeModel_vertexCone))

end SpineModels

end
