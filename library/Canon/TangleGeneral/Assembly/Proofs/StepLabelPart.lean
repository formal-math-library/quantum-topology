import Canon.Lemmas.InfinityCat.SingularKan
import Canon.TangleGeneral.Assembly.Proofs.RegularReading
import Canon.TangleGeneral.Glued.Proofs.SectionsCover

/-!
# Values on a part of the regular labels

Theories over simplices of planes are pulled back along any map into the singular simplices of the
labels.  Along a weak equivalence a theory is read, up to weak equivalence, as a section over the
part.

## Main definitions

* `TangleGeneral.partValues c π j`: the values over a part.
* `TangleGeneral.partReading c π j`: the section over a part of a theory.

## Main results

* `TangleGeneral.isWeakEquivalence_partReading`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherTangle
open TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Descent (Planes theories singularSpace singPlanes proj)
open TangleGeneral.Glued (sectionSpace sectionSpaceRestrict)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X : Type} [TopologicalSpace X] (π : C(X, Planes r e n))
  {L : SSet.{0}} (j : L ⟶ singularSpace X)

/-- **The values over a part** of the singular simplices. -/
abbrev partValues : pullback (pullback.snd (proj r c) (singPlanes π)) j ⟶ L :=
  pullback.snd _ _

/-- They are pulled back. -/
theorem isPullback_partValues : IsPullback (partValues c π j) (pullback.fst _ _) j
    (pullback.snd (proj r c) (singPlanes π)) :=
  (IsPullback.of_hasPullback _ _).flip

/-- The values over a part form a Kan fibration. -/
theorem fibration_partValues [Fibration (proj r c)] : Fibration (partValues c π j) :=
  have : Fibration (pullback.snd (proj r c) (singPlanes π)) := Canon.fibration_pullback_snd _ _
  HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)

/-- **The section over a part of a theory.** -/
def partReading : theories c π ⟶ sectionSpace (partValues c π j) :=
  Descent.reading c π ≫ sectionSpaceRestrict (isPullback_partValues c π j)

/-- **Theories are their sections over a weakly equivalent part**, when reading is a weak
equivalence. -/
theorem isWeakEquivalence_partReading [Fibration (proj r c)] (hj : Canon.IsWeakEquivalence j)
    (h : Canon.IsWeakEquivalence (Descent.reading c π)) :
    Canon.IsWeakEquivalence (partReading c π j) :=
  have : Fibration (pullback.snd (proj r c) (singPlanes π)) := Canon.fibration_pullback_snd _ _
  h.comp (Glued.isWeakEquivalence_sectionSpaceRestrict _ hj)

end TangleGeneral
