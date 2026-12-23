/-
Strict angle structures imply 1-efficiency.
-/
import Canon.SpineCalculus.AngleStructure
import Canon.ThreeDIndex.NormalSurface
import Canon.Manifold3.BoundaryTori
import Canon.TopManifold.Orientation
import Canon.TuraevViro.IdealTriangulation

/-!
# Strict angle structures imply 1-efficiency
-/

open TuraevViro

namespace SpineCalculus

/-- **Strict angle structures imply 1-efficiency.**  Let `M` be a compact orientable 3-manifold
whose boundary consists of `r ≥ 1` tori.  An ideal triangulation of it that admits a strict angle
structure is 1-efficient: its only closed connected normal surfaces of non-negative Euler
characteristic are, up to normal isotopy, the vertex-linking tori.

Catalogue: qt-thm-w-step-strict-angle-implies-one-efficient
Convention: `M` is the compact manifold and the vertices of the tetrahedra are cut off, so the triangulation is one of its interior; `IsOneEfficient` takes normal surfaces up to normal isotopy and asks of the vertex link that its Euler characteristic be zero, it being here a boundary torus. -/
theorem isOneEfficient_of_strictAngleStructure {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (ho : Nonempty (TopManifold.Orientation 3 M)) {r : ℕ} (hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (T : GluedTetrahedra M) (hT : T.IsIdeal)
    (hα : Nonempty (StrictAngleStructure T)) : T.IsOneEfficient :=
  sorry

end SpineCalculus
