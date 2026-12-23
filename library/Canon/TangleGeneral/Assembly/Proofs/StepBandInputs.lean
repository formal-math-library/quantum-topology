import Canon.TangleGeneral.Assembly.Proofs.StepBandTimed
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations

/-!
# The configurations of a step with the boundaries of caps as values

Let the members of a boundary lie in the band with intervals, received at the bottom as a straight
attaching map, and let a homotopy at the bottom join this to the attaching map of caps.  Then the
configurations on the band with a path from their value take the ends of these paths as boundaries
of caps, and the maps out of the bottom have sections of them which on the boundaries are exactly
restriction along the attaching map.

## Main definitions

* `TangleGeneral.stepConfigurations`, `stepLabel`, `stepBoundary`: the configurations.
* `TangleGeneral.stepSections`: their sections from maps out of the bottom.

## Main results

* `TangleGeneral.stepSections_boundary`: on the boundaries these are the maps.
* `TangleGeneral.kanComplex_stepConfigurations`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (SlicedLabel labelPlane)
open TangleGeneral.Higher (Mark markedPart)
open TangleGeneral.Local (Diagram prism tensorMapIso)
open TangleGeneral.Glued
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {k n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P) (π : C(P × B, Descent.Planes 0 k n))
  {A : Diagram (k + (n + 1))} (a : elementDegree T ⋙ prism A ⟶ timedBandLabels q π)
  (Z : Diagram (k + (n + 1)))

/-- The straight values of configurations: restriction to the members of the boundary. -/
abbrev straightValue : timedBandSpace q π Z ⟶ mapSpace A Z :=
  singOverValue Z (graphOver a)

/-- **The configurations of a step**: those on the band, with a path from their straight value. -/
abbrev stepConfigurations : SSet.{0} :=
  withPaths (straightValue q π a Z)

/-- Their labels. -/
abbrev stepLabel : stepConfigurations q π a Z ⟶ T :=
  withPathsFst (straightValue q π a Z) ≫ timedBandLabel q π Z

/-- The boundaries of caps on them: the ends of the paths. -/
abbrev stepBoundary : stepConfigurations q π a Z ⟶ mapSpace A Z :=
  pathEndValue (straightValue q π a Z)

/-- Over a target they form a Kan complex. -/
theorem kanComplex_stepConfigurations [SSet.KanComplex T] {Z : Diagram (k + (n + 1))}
    (hZ : Local.IsTarget Z) : SSet.KanComplex (stepConfigurations q π a Z) := by
  have := Canon.mapSpace.kanComplex (X := A) hZ.fibrant
  have := Canon.mapSpace.kanComplex (X := IntN (k + (n + 1))) hZ.fibrant
  have := HigherCat.kanComplex_tensor T (mapSpace (IntN (k + (n + 1))) Z)
  have := fibration_timedBandLabel_timedBandRestrict q π Z hZ
  have : SSet.KanComplex (timedBandSpace q π Z) :=
    isFibrant_of_fibration (lift (timedBandLabel q π Z) (timedBandRestrict q π Z))
  exact kanComplex_withPaths _

/-- Over a target their labels are a fibration. -/
theorem fibration_stepLabel {Z : Diagram (k + (n + 1))} (hZ : Local.IsTarget Z) :
    Fibration (stepLabel q π a Z) := by
  have := Canon.mapSpace.kanComplex (X := A) hZ.fibrant
  have := Canon.mapSpace.kanComplex (X := IntN (k + (n + 1))) hZ.fibrant
  have := fibration_timedBandLabel_timedBandRestrict q π Z hZ
  have := HigherCat.fibration_fst T (mapSpace (IntN (k + (n + 1))) Z)
  have := fibration_withPaths_fst (straightValue q π a Z)
  have : Fibration (timedBandLabel q π Z) :=
    lift_fst (timedBandLabel q π Z) (timedBandRestrict q π Z) ▸ inferInstanceAs
      (Fibration (lift (timedBandLabel q π Z) (timedBandRestrict q π Z) ≫ fst _ _))
  exact inferInstanceAs (Fibration (withPathsFst (straightValue q π a Z) ≫ timedBandLabel q π Z))

variable (w : Mark k n) (b : C(P × B, SlicedLabel 0 k n))
  (hb : ∀ z, labelPlane 0 k n (b z) = π z) {straight att : A ⋙ tensorRight T ⟶
    (markedPart k n 0).toDiagram}
  (hstraight : ∀ (m : SimplexCategory) (s : T.obj (op m)),
    a.app (element s) ≫ (timedBandReceive q π w b hb).app (element s) =
      simplexOfParams A s ≫ straight)
  (H : (A ⋙ tensorRight T) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (markedPart k n 0).toDiagram)
  (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = straight.app j) (h₁ : ∀ j, SSet.ι₁ ≫ H.app j = att.app j)

variable (T) in
/-- The paths in families of boundaries which the homotopy gives to maps out of the bottom. -/
def bottomPaths :
    mapSpace (markedPart k n 0).toDiagram Z ⟶ (ihom T).obj (pathSpace (mapSpace A Z)) :=
  pathsOfHomotopy T (Canon.mapSpace.precompHomotopy H Z ≫ (tensorMapIso A Z T).hom)

include hstraight h₀ in
/-- The paths start at the straight values. -/
theorem timedBandSection_straightValue :
    timedBandSection q π Z w b hb ≫ sectionSpaceι _ ≫ (ihom T).map (straightValue q π a Z) =
      bottomPaths T Z H ≫ (ihom T).map (pathSpace.ev (mapSpace A Z) 0) := by
  rw [bottomPaths, pathsOfHomotopy_ev]
  refine (memberSection_graphOver Z a _ straight hstraight).trans ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (Canon.mapSpace.ι₀_precompHomotopy h₀ Z).symm

/-- **The sections of the configurations** given by maps out of the bottom. -/
def stepSections :
    mapSpace (markedPart k n 0).toDiagram Z ⟶ sectionSpace (stepLabel q π a Z) :=
  pathSection (timedBandSection q π Z w b hb) (bottomPaths T Z H)
    (timedBandSection_straightValue q π a Z w b hb hstraight H h₀)

include h₁ in
/-- **On the boundaries of caps the sections are exactly the maps.** -/
theorem stepSections_boundary :
    stepSections q π a Z w b hb hstraight H h₀ ≫ sectionSpaceι _ ≫
        (ihom T).map (stepBoundary q π a Z) =
      mapSpace.precomp att Z ≫ (tensorMapIso A Z T).hom := by
  rw [stepSections, pathSection_value, bottomPaths, pathsOfHomotopy_ev, ← Category.assoc]
  exact congrArg (· ≫ _) (Canon.mapSpace.ι₁_precompHomotopy h₁ Z)

end TangleGeneral

end
