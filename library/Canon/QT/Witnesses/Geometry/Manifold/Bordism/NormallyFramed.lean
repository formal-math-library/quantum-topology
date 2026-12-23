import Canon.Geometry.Manifold.Bordism.NormallyFramed
import Canon.Geometry.Manifold.Bordism.NormallyFramed.Sanity

open scoped Manifold

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Bordism.NormallyFramed

open _root_.Manifold _root_.Manifold.NormallyFramedImmersion

/-- The half-plane, vertical over the x-axis in `ℝ³`, framed by `e₂`
(`Manifold.NormallyFramedImmersion.halfPlane`). -/
abbrev halfPlane :
    NormallyFramedImmersion (𝓡∂ 2) (EuclideanHalfSpace 2) Unit (Fin 2 ⊕ Fin 1) :=
  _root_.Manifold.NormallyFramedImmersion.halfPlane

/-- The boundary line of the half-plane, with inward normal `e₀`
(`Manifold.NormallyFramedImmersion.halfPlaneBoundary`). -/
abbrev halfPlaneBoundary : halfPlane.BoundaryPiece 𝓘(ℝ, ℝ) ℝ :=
  _root_.Manifold.NormallyFramedImmersion.halfPlaneBoundary

/-- The cylinder, drawn flat as an annulus in `ℝ² × 0 ⊂ ℝ³`, a bordism `S¹ → S¹`
(`Manifold.NormallyFramedImmersion.cylinder`). -/
abbrev cylinder : Bordism.StabilizedSurfaceBordism annModel Ann (𝓡 1) S1 S1 :=
  _root_.Manifold.NormallyFramedImmersion.cylinder

end QT.Witnesses.Geometry.Manifold.Bordism.NormallyFramed
