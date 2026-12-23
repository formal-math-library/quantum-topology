import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.BoundaryFamily
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MarkedSlices
import Canon.TangleGeneral.DimensionOne.Proofs.BaseWiring
import Canon.TangleGeneral.Generation.Proofs.SignedProjection
import Canon.TangleGeneral.Glued.Proofs.Discs

/-!
# Configurations at the ends of minima with caps

Maps out of configurations over a simplex of turns restrict, along the two ends of the minima
over it, to maps on the boundary of the cell.  With a cap on this boundary they are the capped
configurations over the turns.  When the boundaries of the sections that theories prescribe are
those of the attached minima, theories with minima give sections of capped configurations.

## Main definitions

* `TangleGeneral.DimensionOne.extremumEnds`: configurations on the boundary of the cell.
* `TangleGeneral.DimensionOne.cappedConfigurations`, `cappedTurn`: those with a cap, and their
  turns.
* `TangleGeneral.DimensionOne.signedEnds`: their ends as maxima, over the signed turns.
* `TangleGeneral.DimensionOne.minimaSection`: the sections of theories with minima.

## Main results

* `TangleGeneral.DimensionOne.kanComplex_configurations`
* `TangleGeneral.DimensionOne.kanComplex_cappedConfigurations`
* `TangleGeneral.DimensionOne.fibration_cappedTurn`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst)
open Canon (mapSpace)
open TangleGeneral.Glued (sectionSpace sectionSpaceι)
open TangleGeneral.Local (Diagram IsTarget singMap graph)
open TangleGeneral.Generation (regularCurves)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {Z : Diagram (k + (0 + 1))}

variable (k Z) in
/-- **Configurations on the boundary of the cell of an extremum**, along its two ends: of a
minimum for `true` and of a maximum for `false`. -/
abbrev extremumEnds (up : Bool) : turns k ⊗ configurations k Z ⟶ mapSpace (cellBoundary k) Z :=
  (boundaryFamily k up).graph.pull Z

variable (k Z) in
/-- The caps on the boundary of the cell. -/
abbrev cellCaps : mapSpace (HigherCat.representable.{0}
    (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))) Z ⟶ mapSpace (cellBoundary k) Z :=
  mapSpace.precomp (HigherCat.representableBoundaryι _) Z

variable (k Z) in
/-- **Configurations at the ends of minima with a cap.** -/
abbrev cappedConfigurations : SSet.{0} :=
  capped (extremumEnds k Z true) (cellCaps k Z)

variable (k Z) in
/-- The turns of capped configurations. -/
abbrev cappedTurn : cappedConfigurations k Z ⟶ turns k :=
  pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫ fst (turns k) (configurations k Z)

variable (k Z) in
/-- **The ends of maxima on capped configurations over the signed turns.** -/
abbrev signedEnds :
    pullback (Generation.forgetSign 0 k) (cappedTurn k Z) ⟶ mapSpace (cellBoundary k) Z :=
  pullback.snd _ _ ≫ pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫
    extremumEnds k Z false

/-- Maps out of configurations over the simplices form a Kan complex. -/
theorem kanComplex_configurations (hZ : IsTarget Z) : SSet.KanComplex (configurations k Z) :=
  have := Canon.mapSpace.kanComplex (X := timedLabelled (basePlanes k Bool)) hZ.fibrant
  have : SSet.KanComplex
      (Local.sing (Local.prism (timedLabelled (basePlanes k Bool))) Z) := this
  have : Fibration (singMap (graph (configBase k)) Z) :=
    Glued.fibration_of_rlp (rlp_singMap_configBase hZ)
  isFibrant_of_fibration (singMap (graph (configBase k)) Z)

/-- Capped configurations form a Kan complex. -/
theorem kanComplex_cappedConfigurations (hZ : IsTarget Z) :
    SSet.KanComplex (cappedConfigurations k Z) :=
  have := kanComplex_configurations hZ
  have := HigherCat.kanComplex_tensor (turns k) (configurations k Z)
  have := Canon.mapSpace.fibration_precomp
    (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))))
    hZ.fibrant
  have := Canon.fibration_pullback_fst (extremumEnds k Z true) (cellCaps k Z)
  isFibrant_of_fibration (pullback.fst (extremumEnds k Z true) (cellCaps k Z))

/-- The turns of capped configurations are a fibration. -/
theorem fibration_cappedTurn (hZ : IsTarget Z) : Fibration (cappedTurn k Z) :=
  have := kanComplex_configurations hZ
  have := Canon.mapSpace.fibration_precomp
    (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))))
    hZ.fibrant
  have := Canon.fibration_pullback_fst (extremumEnds k Z true) (cellCaps k Z)
  have := HigherCat.fibration_fst (turns k) (configurations k Z)
  inferInstance

variable {a : cellBoundary k ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram}

/-- **The sections of capped configurations of theories with minima**, attached along `a`, whose
ends are those of the sections that theories prescribe. -/
abbrev minimaSection
    (hv : configSection (markedSlices k) Z ≫ sectionSpaceι _ ≫
        (ihom (turns k)).map (extremumEnds k Z true) =
      mapSpace.precomp a Z ≫ (Local.tensorMapIso (cellBoundary k) Z (turns k)).hom) :
    pullback (mapSpace.precomp a Z) (mapSpace.precomp (Functor.whiskerRight
      (HigherCat.representableBoundaryι _) (tensorRight (turns k))) Z) ⟶
        sectionSpace (cappedTurn k Z) :=
  pairsSection (HigherCat.representableBoundaryι _) hv

end TangleGeneral.DimensionOne
