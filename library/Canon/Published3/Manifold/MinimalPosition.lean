import Canon.Export.CGP.IsotopyOff
import Canon.Published3.Manifold.TransverseSurfaces
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen

/-!
# Surfaces in minimal position

Two transverse closed surfaces in a 3-manifold meet in finitely many circles. If one surface is
moved by an isotopy, the number of circles changes; the surfaces are in minimal position when no
isotopy makes it smaller.

## Main definition

* `Published3.AreInMinimalPosition I S T`: the surfaces `S` and `T` meet in as few curves as
  possible.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The closed surfaces `S` and `T` in the interior of the manifold `M` are in **minimal position**:
they are transverse, and no surface isotopic to `T` and transverse to `S` meets `S` in fewer curves.
The curves are the connected components of the intersection.

See more: standard textbooks
Convention: the isotopies of `T` are those of `M` that move points of a compact subset of the interior only. -/
def AreInMinimalPosition (S T : Set M) : Prop :=
  AreTransverseSurfaces (𝓡 2) (𝓡 2) I S T ∧
    ∀ h : M → M, Export.IsIsotopicToIdOff I (I.boundary M) h →
      AreTransverseSurfaces (𝓡 2) (𝓡 2) I S (h '' T) →
        ENat.card (ConnectedComponents ↥(S ∩ T)) ≤ ENat.card (ConnectedComponents ↥(S ∩ h '' T))

end Published3
