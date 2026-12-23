/-
Tests for surgery along framed links.
-/
import Canon.Models.UnitUnknotCharts
import Canon.Topology.ThreeManifold.HomologySphere.FiniteType

/-!
# Tests for surgery along framed links

Surgery on the 3-sphere along the unknot with a unit framing gives the 3-sphere back, and it does
not give euclidean space.  The underlying space of the result is unique.
-/

noncomputable section

namespace FramedLink

open RoundSphereHomology UnitUnknotSurgery
open scoped Manifold ContDiff

section

variable {X : Type} [TopologicalSpace X] (L : FramedLink X) {EX HX : Type*} [NormedAddCommGroup EX]
  [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX] {𝓧 : ModelWithCorners ℝ EX HX}
  [ChartedSpace HX X] [IsManifold 𝓧 ∞ X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ EX = 3)] {o : ManifoldOrientation 𝓧 X}
  {g : L.ι → Circle × Circle → Circle × Circle}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {𝓨 : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold 𝓨 ∞ Y] [SecondCountableTopology Y]
  [Fact (Module.finrank ℝ EY = 3)] {o' : ManifoldOrientation 𝓨 Y}
  {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {𝓩 : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace HZ Z] [IsManifold 𝓩 ∞ Z] [SecondCountableTopology Z]
  [Fact (Module.finrank ℝ EZ = 3)] {o'' : ManifoldOrientation 𝓩 Z}

/-- The space that results from a surgery is unique. -/
theorem IsSurgeryResult.nonempty_homeomorph (h : L.IsSurgeryResult o g o')
    (h' : L.IsSurgeryResult o g o'') : Nonempty (Y ≃ₜ Z) :=
  ⟨h.choose.symm.trans h'.choose⟩

end

/-- Surgery on the 3-sphere along the unknot with a unit framing gives the 3-sphere. -/
theorem exists_isSurgeryResult_threeSphere : ∃ L : FramedLink threeSphere, Nonempty L.ι ∧
    L.IsSurgeryResult threeSphere.orientation (fun _ => id) threeSphere.orientation :=
  ⟨fatLink, ⟨pt0⟩, isSurgeryResult_unitUnknot⟩

/-- No surgery along this unknot gives euclidean space. -/
theorem not_isSurgeryResult_euclideanSpace
    (g : fatLink.ι → Circle × Circle → Circle × Circle)
    (o : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ fatLink.IsSurgeryResult threeSphere.orientation g o := fun ⟨e, _⟩ => by
  have := compactSpace_dom
  have := e.compactSpace
  exact not_compactSpace_iff.2 (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))) this

end FramedLink

end
