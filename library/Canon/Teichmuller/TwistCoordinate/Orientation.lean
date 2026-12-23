/-
Orientations of topological surfaces by charts.
-/
import Canon.Surface.IdealTriangulation
import Canon.Topology.OrientationPreserving
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Orientations of surfaces by charts

A surface of this library need not be smooth, so its orientations are given by charts whose
changes of coordinates have local degree one.  An ideal triangulation orients its surface: the
faces list their sides counterclockwise, and two sides that are glued run oppositely.

## Main definitions

* `FurtherTheory.IsOrientedAtlas o`: the charts `o` orient the surface.
* `FurtherTheory.positiveCharts T`: the positive charts of the orientation of an ideal
  triangulation.
-/

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S]

/-- **Oriented atlases** of a topological surface: the charts `o` cover the surface, and their
changes of coordinates preserve orientation.

See more: standard textbooks
Convention: the surface is a topological one, so that a change of coordinates is a homeomorphism; it preserves orientation when it has local degree one and need not be differentiable; the atlas need not be maximal. -/
def IsOrientedAtlas (o : Set (OpenPartialHomeomorph S ℂ)) : Prop :=
  (∀ x, ∃ e ∈ o, x ∈ e.source) ∧ ∀ e ∈ o, ∀ e' ∈ o, ∀ x ∈ e.source ∩ e'.source,
    IsOrientationPreservingAt (e' ∘ e.symm) (e x)

/-- **The orientation of an ideal triangulation**: the charts of the surface in which its faces are
positive.  A face is read in the plane as the triangle with the corners `0`, `1`, `i`, in this
counterclockwise order, and the chart carries it with local degree one at its interior points.

See more: standard textbooks
Convention: the orientation is given by its positive charts; the faces list their corners and sides counterclockwise, and glued sides run oppositely, so that the faces orient the surface together. -/
def positiveCharts {F E : Type*} (T : Surface.IdealTriangulation S F E) :
    Set (OpenPartialHomeomorph S ℂ) :=
  {e | ∀ (f : F) (σ : ℂ → S),
    (∀ x : Surface.idealTriangle, σ (x.1 1 + x.1 2 * Complex.I) = T.faceMap f x) →
    ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → σ z ∈ e.source →
      IsOrientationPreservingAt (e ∘ σ) z}

/-- An ideal triangulation orients its surface. -/
instance {F E : Type*} :
    CoeOut (Surface.IdealTriangulation S F E) (Set (OpenPartialHomeomorph S ℂ)) :=
  ⟨positiveCharts⟩

end FurtherTheory
