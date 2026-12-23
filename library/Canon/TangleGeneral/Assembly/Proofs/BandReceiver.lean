import Canon.TangleGeneral.Assembly.Proofs.BandSlices
import Canon.TangleGeneral.Assembly.Proofs.StepBandSquares

/-!
# Tangles on a band received by labels

Let a space over the band times the parameters have its simplices read in labels as those of the
band.  The tangles labelled over its simplices of planes map into those labelled on the band, and
received in the labels they are the tangles labelled over the simplices of the labels.  So the
configurations of a theory, read on the band inside a part of the labels, are its section over
the part.

## Main definitions

* `TangleGeneral.bandMembersAlong`: the tangles labelled over a space over the band.

## Main results

* `TangleGeneral.bandFibreSection_bandValue_partReading`: configurations of theories on the band.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels
open TangleGeneral.Local (Diagram)
open TangleGeneral.Descent (Planes singularSpace singPlanes planeMembers membersBase)
open TangleGeneral.Glued (element baseOver receiveOver prismedOver sectionSpaceMap
  sectionSpaceRestrict)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {r e n : ℕ} {T E L : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ singularSpace P) (π : C(P × B, Planes r e n)) {X : Type} [TopologicalSpace X]
  (πX : C(X, Planes r e n)) (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z)
  (u : E ⟶ singularSpace B ⊗ T) {p : E ⟶ T} (hp : p = u ≫ snd (singularSpace B) T)
  {ψ : E ⟶ singularSpace X} (hψ : ψ = u ≫ bandSimplices q b)

/-- **The tangles labelled over the simplices of a space over the band**, in those labelled on
the band. -/
def bandMembersAlong : planeMembers (ψ ≫ singPlanes πX) ⟶
    (CategoryOfElements.map p).op ⋙ prismedOver (bandLabels q π) :=
  eqToHom (congrArg (fun w ↦ planeMembers (w ≫ singPlanes πX)) hψ) ≫
    ({ app := fun x ↦ (bandMembers q π πX b hb).app ((CategoryOfElements.map u).op.obj x)
       naturality := fun _ _ f ↦ (bandMembers q π πX b hb).naturality
        ((CategoryOfElements.map u).op.map f) } :
      planeMembers ((u ≫ bandSimplices q b) ≫ singPlanes πX) ⟶
        (CategoryOfElements.map (u ≫ snd (singularSpace B) T)).op ⋙
          prismedOver (bandLabels q π)) ≫
    eqToHom (congrArg (fun w ↦ (CategoryOfElements.map w).op ⋙ prismedOver (bandLabels q π))
      hp.symm)

/-- They keep the empty tangles. -/
theorem membersBase_bandMembersAlong (x : (Functor.Elements E)ᵒᵖ) :
    (membersBase (ψ ≫ singPlanes πX)).app x ≫ (bandMembersAlong q π πX b hb u hp hψ).app x =
      (baseOver (bandBase q π)).app
        ((CategoryOfElements.map p).op.obj x) := by
  subst hψ hp
  exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (membersBase_bandMembers q π πX b hb ((CategoryOfElements.map u).op.obj x))

/-- Received, they are the tangles labelled over the simplices of the labels. -/
theorem bandMembersAlong_receive {L' : SimplexCategoryᵒᵖ} (s : E.obj L') :
    (bandMembersAlong q π πX b hb u hp hψ).app (element s) ≫
        (receiveOver (bandReceive q π πX b hb)).app
          (element (p.app L' s)) =
      Descent.simplexIncl πX (ψ.app L' s) := by
  subst hψ hp
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (bandMembers_receive q π πX b hb (u.app L' s))

variable {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) (j : L ⟶ singularSpace X)
  (i : E ⟶ L) (hij : i ≫ j = u ≫ bandSimplices q b)

/-- **Configurations of theories on the band, read in a part of the labels,** are the section
over the part, restricted to the band. -/
theorem bandFibreSection_bandValue_partReading :
    bandFibreSection q π πX b hb c ≫
        sectionSpaceRestrict
          (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
            p).flip ≫
        sectionSpaceMap
          (bandValue c (baseOver (bandBase q π)) p
            ((i ≫ j) ≫ singPlanes πX) (bandMembersAlong q π πX b hb u hp hij)
            (membersBase_bandMembersAlong q π πX b hb u hp hij))
          (bandValue_snd c _ _ _ _ _) =
      partReading c πX j ≫ sectionSpaceRestrict (isPullback_bandToPart c πX j i) :=
  fibreSection_bandValue_partReading c πX j i _ _ _
    (membersBase_bandMembersAlong q π πX b hb u hp hij) _
    (Glued.baseOver_receiveOver _ _ _ (bandBase_receive q π πX b hb))
    (bandMembersAlong_receive q π πX b hb u hp hij)

end TangleGeneral
