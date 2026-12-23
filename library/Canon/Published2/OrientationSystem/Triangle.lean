/-
Coherent orientations of disks that extend to the triangles of three subsets.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation

/-!
# Coherent orientations of triangles

The holomorphic triangles of a Heegaard triple are counted with signs, which come from a coherent
system of orientations of the classes of triangles.  Such a system is compatible, by splicing disks
at the three corners, with coherent systems for the three pairs.

## Main definitions

* `Published2.OrientationSystem.HasTriangleSystem oab obc oac`: some coherent system for the
  triangles is compatible with the coherent systems `oab`, `obc`, `oac` for the disks of the three
  pairs.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.OrientationSystem

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ Tγ : Set X}

/-- The coherent systems `oab`, `obc`, `oac` of orientations for the disks of the pairs of `Tα`,
`Tβ`, `Tγ` *have a compatible system for the triangles*: for any paths of almost complex structures
at the three vertices, from the sets that the systems orient, some coherent system of orientations
for the triangles is compatible with them under splicing.  The almost complex structures over the
triangle are taken from `𝒦`. The first corners in the set `G` have even degree, which is no
condition for `G = ∅`.

See more: ozsvath-szabo-holomorphic-disks p.66
Convention: one system orients the triangles of all Spin^c structures of the Heegaard triple. -/
def HasTriangleSystem (oab : CoherentOrientation 𝒥ab Tα Tβ) (obc : CoherentOrientation 𝒥bc Tβ Tγ)
    (oac : CoherentOrientation 𝒥ac Tα Tγ) (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    (G : Set ↥(Tα ∩ Tβ)) : Prop :=
  ∀ Jab ∈ 𝒥ab, ∀ Jbc ∈ 𝒥bc, ∀ Jac ∈ 𝒥ac,
    Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)

end Published2.OrientationSystem
