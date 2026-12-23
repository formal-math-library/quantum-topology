/-
Charts, from discs with holes, of the pieces of a surface cut along curves.
-/
import Canon.Surface.ESurface
import Canon.Surface.PlanarModel
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Charts of the pieces of a surface cut along curves

A chart of a piece is a map of a model disc with holes in the plane which is an
orientation-preserving bijection of the interior onto the piece and sends each boundary circle
onto a curve of the surface.  Two boundary circles may have the same image.

## Main definition

* `Surface.IsPieceChart X D V R a φ`: `φ` is a chart of a piece of `S` cut along `D`.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The map `φ` from the plane to the oriented surface preserves orientation at `z`: some
linear isomorphism `A` from `ℂ`, with its usual orientation, onto the tangent space at `φ z`
carries orientation to orientation, and read in the chart at `φ z` and through `A` the map has
local degree one at `z`. -/
def PreservesOrientationAt (o : Manifold.Orientation I S) (φ : ℂ → S) (z : ℂ) : Prop :=
  ∃ A : ℂ ≃ₗ[ℝ] TangentSpace I (φ z),
    _root_.Orientation.reindex ℝ (TangentSpace I (φ z))
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
        (_root_.Orientation.map (Fin 2) A Complex.orientation) = o.toFun (φ z) ∧
      IsOrientationPreservingAt (fun w => A.symm (extChartAt I (φ z) (φ w))) z

/-- The set `U` is a piece of the surface cut along the curves in `D`: a connected component of
what is left of the interior of the surface when the curves in `D` are removed. -/
def IsCutComponent (I : ModelWithCorners ℝ E H) (D : Set (Set S))
    (U : Set S) : Prop :=
  ∃ x ∈ (I.boundary S ∪ ⋃₀ D)ᶜ, U = connectedComponentIn (I.boundary S ∪ ⋃₀ D)ᶜ x

/-- The set `d` is a boundary circle of the surface: a connected component of its boundary. -/
def IsBoundaryCircle (I : ModelWithCorners ℝ E H) (d : Set S) : Prop :=
  ∃ x ∈ I.boundary S, d = connectedComponentIn (I.boundary S) x

/-- The map `φ` is a chart, by the disc with holes given by `R` and `a`, of a piece of the
e-surface cut along the curves in `D`, with distinguished points in `V`: it is continuous on
the model, maps its interior injectively and preserving orientation onto a piece, maps each
boundary circle injectively onto a curve of `D` or a boundary circle of the surface, and sends
the lowest points of the circles into `V`.  Two circles may have the same image. -/
def IsPieceChart (X : ESurface I S) (D : Set (Set S)) (V : Set S) (R : ℝ) (a : Finset ℂ)
    (φ : ℂ → S) : Prop :=
  ContinuousOn φ (Planar.holedDisc R a) ∧ InjOn φ (Planar.openHoledDisc R a) ∧
    IsCutComponent I D (φ '' Planar.openHoledDisc R a) ∧
    (∀ z ∈ Planar.openHoledDisc R a, PreservesOrientationAt X.orientation φ z) ∧
    (∀ C ∈ Planar.circles R a,
      InjOn φ C ∧ (φ '' C ∈ D ∨ IsBoundaryCircle I (φ '' C))) ∧
    MapsTo φ (Planar.vertices R a) V

/-- The members of `G` which meet the open set `U`. -/
def seamsIn (G : Set (Set S)) (U : Set S) : Set (Set S) :=
  {A | A ∈ G ∧ (A ∩ U).Nonempty}

end Surface
