import Canon.Geometry.Manifold.MorseTheory.FramedFunction
import Canon.Geometry.Manifold.MorseTheory.FramedFunction.Sanity
import Mathlib.Geometry.Manifold.Instances.Sphere

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.MorseTheory.FramedFunction

/-- The unit sphere `S² = {x ∈ ℝ³ : |x| = 1}`. -/
abbrev TwoSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The closed surface `S²` as a bundled manifold on the model `𝓡 2`. -/
def twoSphere : _root_.Manifold.ModelManifold.{0} (𝓡 2) := ⟨TwoSphere⟩

theorem twoSphere_carrier : twoSphere.carrier = TwoSphere := rfl

/-- `S²` is compact and non-empty (the north pole), so it is a closed surface, unlike the
line. -/
theorem twoSphere_compact : CompactSpace TwoSphere ∧ Nonempty TwoSphere :=
  ⟨inferInstance, ⟨⟨EuclideanSpace.single 0 1,
    by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_single, norm_one]⟩⟩⟩

end QT.Witnesses.Geometry.Manifold.MorseTheory.FramedFunction
