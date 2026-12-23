/-
Patches with two smooth coordinates on a surface.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Regular surface patches

The elementary theory of surfaces describes a subset `S` of space near each of its points by two
coordinates: a smooth map `x` of an open set of the plane that is a homeomorphism onto an open
piece of `S` and has no direction in which its differential vanishes.

## Main definition

* `Published.DifferentialGeometry.IsRegularSurfacePatch S U x`: the map `x` on the set `U` is a
  regular surface patch of the set `S`.
-/

open scoped ContDiff

namespace Published.DifferentialGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map `x` on the set `U` is a **regular surface patch** of the set `S`, also called a local
parametrisation of `S`: `U` is an open set of a real plane, `x` maps it homeomorphically onto the
part of `S` inside some open set of the surrounding space, and on `U` it is smooth with injective
differential.

See more: Petrunin, Zamora Barrera, What is differential geometry: curves and surfaces,
arXiv:2012.11814, §8F (local parametrizations, chart)
Convention: smooth is `C^∞`; the plane is any real normed space of dimension two and the surrounding space any real normed space, which is `ℝ³` in the classical theory; the values of `x` off `U` carry no condition; the empty patch is allowed. -/
structure IsRegularSurfacePatch (S : Set F) (U : Set E) (x : E → F) : Prop where
  /-- The parameters are taken from a plane. -/
  finrank_eq : Module.finrank ℝ E = 2
  /-- The domain is open in the plane. -/
  isOpen : IsOpen U
  /-- The image is an open piece of the set. -/
  exists_image_eq : ∃ V : Set F, IsOpen V ∧ x '' U = S ∩ V
  /-- The map is a homeomorphism onto its image. -/
  isEmbedding : Topology.IsEmbedding fun q : U => x q
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ x U
  /-- The differentials are injective. -/
  injective_fderiv : ∀ q ∈ U, Function.Injective (fderiv ℝ x q)

end Published.DifferentialGeometry
