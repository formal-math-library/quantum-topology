/-
The surface of a diagram and the maximal cut system of each colour.
-/
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.HandleCalculus.DiagramModels.SumGluing
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Trisection.Proofs.Standard.Sides

/-!
# The colours of a diagram as maximal cut systems

The surface of a trisection diagram is a closed connected surface of the genus of the diagram, so
the curves of each colour are a maximal cut system of it.

## Main results

* `HandleCalculus.nonempty_homeomorph_diagramSurface`, `HandleCalculus.compactSpace_diagramSurface`.
* `HandleCalculus.exists_cutVertex_colour`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable (T : Trisection.Diagram)

/-- The surface of a diagram is the boundary surface of a handlebody of the genus. -/
theorem nonempty_homeomorph_diagramSurface :
    Nonempty (T.surface.carrier ≃ₜ frontier (Manifold3.handlebody T.genus)) := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram 0
  obtain ⟨e⟩ := hd.isHeegaardSplitting.nonempty_homeomorph_inter
  exact ⟨hj.toHomeomorph.trans ((Homeomorph.setCongr hr).trans e)⟩

/-- The surface of a diagram is compact. -/
theorem compactSpace_diagramSurface : CompactSpace T.surface.carrier := by
  obtain ⟨e⟩ := nonempty_homeomorph_diagramSurface T
  have : CompactSpace (frontier (Manifold3.handlebody T.genus)) :=
    isCompact_iff_compactSpace.1 ((Manifold3.isCompact_handlebody _).of_isClosed_subset
      isClosed_frontier (Manifold3.isClosed_handlebody _).frontier_subset)
  exact e.symm.compactSpace

/-- The curves of each colour are a maximal cut system. -/
theorem exists_cutVertex_colour (c : Fin 3) :
    ∃ x : Canon.CutVertex T.genus T.surface.carrier, x.curve = Standard.colourCurve T c := by
  have := compactSpace_diagramSurface T
  have := DiagramModels.connectedSpace_surface T
  let S : Canon.ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  obtain ⟨e⟩ := nonempty_homeomorph_diagramSurface T
  obtain ⟨f⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard T.genus
  obtain ⟨d⟩ := Surface.nonempty_homeomorph_closedModel_standard T.genus
  have hχ : Canon.HasEulerChar S.carrier (2 - 2 * (T.genus : ℤ)) :=
    (Canon.StandardSurface.hasEulerChar_surface T.genus).of_homeomorph
      ((e.trans f).trans d.symm).symm
  exact ⟨⟨Standard.colourCurve T c, Standard.isCutSystem_colourCurve T c, fun γ hγ =>
    (Standard.isCutSystem_colourCurve T c).not_isPreconnected_compl_sdiff (S := S) hχ γ hγ⟩, rfl⟩

end HandleCalculus

end
