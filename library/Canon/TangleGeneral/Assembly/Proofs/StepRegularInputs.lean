import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.TangleGeneral.Assembly.Proofs.BandAlong
import Canon.TangleGeneral.Assembly.Proofs.SliceReading
import Canon.TangleGeneral.Assembly.Proofs.StepBandCompare
import Canon.TangleGeneral.Assembly.Proofs.StepBandInputs
import Canon.TangleGeneral.Assembly.Proofs.StepPathValues
import Canon.TangleGeneral.Assembly.Proofs.StepRegularBand

/-!
# The values over an object for the configurations of a step

The configurations of a step are those on a band of spheres with intervals, with paths from their
straight values.  Over an object these are compared with the configurations on the band in the
truncation, whose sections are those of the theories without critical points.  So discs gluing the
band to the labels and the boundary values of universal caps before the paths give the values over
the object which a step needs.

## Main definitions

* `TangleGeneral.alongBandValues`: compared configurations over a band in a part of labels.
* `TangleGeneral.timedBandValues`: configurations over an object, on the band, as theories.
* `TangleGeneral.timedBandCaps`: universal caps, as configurations on the band.
* `TangleGeneral.RegularValues.ofTimedBand`: the values.

## Main results

* `TangleGeneral.nonempty_regularValues_stepBoundary`: values over every object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (snd toUnit)
open Canon (mapSpace componentsSubcomplex)
open HigherCat HigherTangle HigherBord
open TangleGeneral.Slices (labelPlane SlicedLabel)
open TangleGeneral.Glued
open TangleGeneral.DimensionOne (constFibre capped familyLabel)
open TangleGeneral.Local (Diagram prism)
open TangleGeneral.Descent (Planes singularSpace)
open TangleGeneral.RegularValues (universalOver)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

/-- A projection which is the second one through an identification with a product is the second
one after the inverse. -/
theorem sphereBand_proj {S T E : SSet.{0}} (θ : S ⊗ T ≅ E) {p : E ⟶ T} (hθ : θ.hom ≫ p = snd S T) :
    p = θ.inv ≫ snd S T := by
  rw [← hθ, Iso.inv_hom_id_assoc]

section Along

variable {r e n : ℕ} {T E L Conf : SSet.{0}} {P B X : Type} [TopologicalSpace P]
  [TopologicalSpace B] [TopologicalSpace X] (q : T ⟶ singularSpace P)
  (π : C(P × B, Planes r e n)) (πX : C(X, Planes r e n)) (b : C(P × B, X))
  (hb : ∀ z, πX (b z) = π z) {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  (θ : singularSpace B ⊗ T ≅ E) {p : E ⟶ T} (hθ : θ.hom ≫ p = snd (singularSpace B) T)
  (j : L ⟶ singularSpace X) (i : E ⟶ L) (hij : i ≫ j = θ.inv ≫ bandSimplices q b)
  {label : Conf ⟶ T} (g : Conf ⟶ bandFibre q π c) (hg : g ≫ bandFibreLabel q π c = label)

/-- **Configurations compared over a band inside a part of the labels, as theories over its
planes.** -/
def alongBandValues :
    pullback label p ⟶ pullback (Descent.proj r c) ((i ≫ j) ≫ Descent.singPlanes πX) :=
  toBandValues c (baseOver (bandBase q π)) p _
    (bandMembersAlong q π πX b hb θ.inv (sphereBand_proj θ hθ) hij)
    (membersBase_bandMembersAlong q π πX b hb θ.inv (sphereBand_proj θ hθ) hij) g hg

/-- They lie over the band. -/
theorem alongBandValues_snd :
    alongBandValues q π πX b hb c θ hθ j i hij g hg ≫
      pullback.snd (Descent.proj r c) ((i ≫ j) ≫ Descent.singPlanes πX) = pullback.snd label p :=
  toBandValues_snd _ _ _ _ _ _ _ _

/-- They are a weak equivalence on sections when the comparison and the readings of slices are. -/
theorem isWeakEquivalence_restrict_alongBandValues [SSet.KanComplex T] [Fibration label]
    [Fibration (configurationsLabel c (baseOver (bandBase q π)))] [Fibration (Descent.proj r c)]
    (hZ : Local.IsTarget Z)
    (hgw : Canon.IsWeakEquivalence g)
    (hread : ∀ t, Canon.IsWeakEquivalence (Descent.reading c (slicePlanes q π t))) :
    Canon.IsWeakEquivalence (sectionSpaceRestrict (IsPullback.of_hasPullback label p).flip ≫
      sectionSpaceMap (alongBandValues q π πX b hb c θ hθ j i hij g hg)
        (alongBandValues_snd q π πX b hb c θ hθ j i hij g hg)) :=
  isWeakEquivalence_restrict_toBandValues c (baseOver (bandBase q π)) p _
    (bandMembersAlong q π πX b hb θ.inv (sphereBand_proj θ hθ) hij)
    (membersBase_bandMembersAlong q π πX b hb θ.inv (sphereBand_proj θ hθ) hij) g hg hgw θ hθ
    fun t ↦ isWeakEquivalence_slice_read_along q π πX b hb c θ hθ (sphereBand_proj θ hθ) hij hZ t
      (hread t)

/-- Sections compared with those of the theories are read as theirs over the part. -/
theorem sections_restrict_alongBandValues {A : SSet.{0}} (sections : A ⟶ sectionSpace label)
    (u : A ⟶ _) (hv : sections ≫ sectionSpaceMap g hg = u ≫ bandFibreSection q π πX b hb c) :
    sections ≫ sectionSpaceRestrict (IsPullback.of_hasPullback label p).flip ≫
        sectionSpaceMap (alongBandValues q π πX b hb c θ hθ j i hij g hg)
          (alongBandValues_snd q π πX b hb c θ hθ j i hij g hg) =
      u ≫ partReading c πX j ≫ sectionSpaceRestrict (isPullback_bandToPart c πX j i) :=
  sections_restrict_toBandValues c (baseOver (bandBase q π)) p _
    (bandMembersAlong q π πX b hb θ.inv (sphereBand_proj θ hθ) hij)
    (membersBase_bandMembersAlong q π πX b hb θ.inv (sphereBand_proj θ hθ) hij) g hg _ _ _ _ hv
    (bandFibreSection_bandValue_partReading q π πX b hb θ.inv (sphereBand_proj θ hθ) c j i hij)

end Along

variable {k n m : ℕ} {T : SSet.{0}} {B₀ : Type} [TopologicalSpace B₀]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B₀)
  (π : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, Planes 0 k n))
  (b : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, SlicedLabel 0 k n))
  (hb : ∀ z, labelPlane 0 k n (b z) = π z)
  (C : NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} (hBL : Band ≤ Lab) (hBD : Band ≤ Disc)
  (proj : (Disc : SSet.{0}) ⟶ T)
  (labelRead : (Lab : SSet.{0}) ⟶ singularSpace (SlicedLabel 0 k n))
  (θ : singularSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ⊗ T ≅ (Band : SSet.{0}))
  (hθ : θ.hom ≫ SSet.Subcomplex.homOfLE hBD ≫ proj = snd _ T)
  (hread : SSet.Subcomplex.homOfLE hBL ≫ labelRead =
    θ.inv ≫ bandSimplices (q ≫ extSing.toSing B₀) b)

/-- **The configurations over an object, on the band, as theories over its planes.** -/
def timedBandValues : pullback (timedFibreLabel q π C x) (SSet.Subcomplex.homOfLE hBD ≫ proj) ⟶
    pullback (Descent.proj 0 (truncatedBase (e := k) (n := n) C x))
      ((SSet.Subcomplex.homOfLE hBL ≫ labelRead) ≫ Descent.singPlanes (labelPlane 0 k n)) :=
  alongBandValues (q ≫ extSing.toSing B₀) π (labelPlane 0 k n) b hb
    (truncatedBase (e := k) (n := n) C x) θ hθ labelRead (SSet.Subcomplex.homOfLE hBL) hread
    (bandCompare q π C x) (bandCompare_label q π C x)

variable {Q L : Diagram (k + (n + 1))} (i : Q ⟶ L)
  (a : elementDegree T ⋙ prism Q ⟶ timedBandLabels q π)
  (P : Set (SSet.π₀ (capped (stepBoundary q π a (Canon.InjectiveReplacement.obj C))
    (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))

/-- The universal caps over an object before the paths. -/
abbrev straightCaps : Set (SSet.π₀ (capped
    (timedFibreι q π C x ≫ straightValue q π a (Canon.InjectiveReplacement.obj C))
    (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))) :=
  universalOver (timedFibreι q π C x) (SSet.mapπ₀
    (constPathCaps (straightValue q π a (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i _)) ⁻¹' P)

/-- **The universal caps over the band, as configurations there.** -/
def timedBandCaps :
    pullback (SSet.Subcomplex.homOfLE hBD ≫ proj)
        (familyLabel (timedFibreLabel q π C x)
          (timedFibreι q π C x ≫ straightValue q π a (Canon.InjectiveReplacement.obj C))
          (mapSpace.precomp i _) (straightCaps q π C x i a P)) ⟶
      pullback (timedFibreLabel q π C x) (SSet.Subcomplex.homOfLE hBD ≫ proj) :=
  pullback.lift (pullback.snd _ _ ≫ (componentsSubcomplex _ _).ι ≫ pullback.fst _ _)
    (pullback.fst _ _) (by rw [Category.assoc, Category.assoc]; exact pullback.condition.symm)

namespace RegularValues

variable (w : Higher.Mark k n) [Mono i]
  {straight : Q ⋙ tensorRight T ⟶ (Higher.markedPart k n 0).toDiagram}
  (hstraight : ∀ (l : SimplexCategory) (s : T.obj (op l)),
    a.app (element s) ≫ (timedBandReceive q π w b hb).app (element s) =
      simplexOfParams Q s ≫ straight)
  (H : (Q ⋙ tensorRight T) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (Higher.markedPart k n 0).toDiagram)
  (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = straight.app j)

/-- **Values over an object for the configurations of a step**, from discs on the band, the
comparison with the band in the truncation and the boundary values of caps before the paths. -/
def ofTimedBand [SSet.KanComplex T] (hC : IsTangleTarget k C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hevOrigin : EvOriginEquivalence k n)
    (hcover : Lab ⊔ Disc = ⊤) (hinf : Lab ⊓ Disc ≤ Band)
    (hM : HigherCat.IsWeakEquivalence (toUnit M)) (hproj : Canon.IsWeakEquivalence proj)
    (hlabelRead : Canon.IsWeakEquivalence labelRead)
    (origin : (Lab : SSet.{0}) _⦋0⦌) (hpos : labelRead.app _ origin = originVertex k n)
    (hcompare : Canon.IsWeakEquivalence (bandCompare q π C x))
    [Fibration (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)]
    (hcaps : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps q π C x hBD proj i a P ≫
        timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)) :
    RegularValues (Higher.regularAttachedPoint k n w) i
      (stepBoundary q π a (Canon.InjectiveReplacement.obj C)) P
      (stepSections q π a (Canon.InjectiveReplacement.obj C) w b hb hstraight H h₀) x := by
  have hZ := (Local.isTarget_replacement hC.isNFoldSegal.1 hK).appendZero
  have := Descent.fibration_proj 0 (truncatedBase (e := k) (n := n) C x) hZ
  have := fibration_timedFibreLabel q π C x hC.isNFoldSegal.1 hK
  let c := truncatedBase (e := k) (n := n) C x
  let q' := q ≫ extSing.toSing B₀
  have : Fibration (configurationsLabel c (baseOver (bandBase q' π))) :=
    fibration_bandFibreLabel q' π c hZ
  have := HigherCat.kanComplex_tensor
    (singularSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) T
  have : SSet.KanComplex (Band : SSet.{0}) := HigherCat.kanComplex_of_isIso θ.inv
  let i₀ := SSet.Subcomplex.homOfLE hBL
  have hF := isWeakEquivalence_restrict_alongBandValues q' π (labelPlane 0 k n) b hb c θ hθ
    labelRead i₀ hread (bandCompare q π C x) (bandCompare_label q π C x) hZ hcompare
    fun _ ↦ isWeakEquivalence_reading_sphere hK hC.isNFoldSegal x _
  exact ofPathConfigurations w hC hK hevOrigin
    (timedBandSection q π (Canon.InjectiveReplacement.obj C) w b hb)
    (bottomPaths T (Canon.InjectiveReplacement.obj C) H)
    (timedBandSection_straightValue q π a _ w b hb hstraight H h₀)
    (timedFibreι q π C x) rfl (timedFibreSection q π w b hb C x)
    (timedFibreSection_incl q π w b hb C x) hBL hBD hcover hinf hM proj hproj labelRead hlabelRead
    origin hpos (isPullback_bandToPart c (labelPlane 0 k n) labelRead i₀)
    (IsPullback.of_hasPullback (timedFibreLabel q π C x) _).flip
    (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)
    (alongBandValues_snd q' π (labelPlane 0 k n) b hb c θ hθ labelRead i₀ hread _ _) hF
    (sections_restrict_alongBandValues q' π (labelPlane 0 k n) b hb c θ hθ labelRead i₀ hread _ _ _
      _ (timedFibreSection_bandCompare q π C x w b hb))
    (IsPullback.of_hasPullback _ _) (timedBandCaps q π C x hBD proj i a P)
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) hcaps

end RegularValues

/-- **Values over every object** for the configurations of a step. -/
theorem nonempty_regularValues_stepBoundary [SSet.KanComplex T] (w : Higher.Mark k n) [Mono i]
    {straight : Q ⋙ tensorRight T ⟶ (Higher.markedPart k n 0).toDiagram}
    (hstraight : ∀ (l : SimplexCategory) (s : T.obj (op l)),
      a.app (element s) ≫ (timedBandReceive q π w b hb).app (element s) =
        simplexOfParams Q s ≫ straight)
    (H : (Q ⋙ tensorRight T) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (Higher.markedPart k n 0).toDiagram)
    (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = straight.app j) (hC : IsTangleTarget k C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hevOrigin : EvOriginEquivalence k n)
    (hcover : Lab ⊔ Disc = ⊤) (hinf : Lab ⊓ Disc ≤ Band)
    (hM : HigherCat.IsWeakEquivalence (toUnit M)) (hproj : Canon.IsWeakEquivalence proj)
    (hlabelRead : Canon.IsWeakEquivalence labelRead)
    (origin : (Lab : SSet.{0}) _⦋0⦌) (hpos : labelRead.app _ origin = originVertex k n)
    (hcompare : ∀ y, Canon.IsWeakEquivalence (bandCompare q π C y))
    (hfib : ∀ y, Fibration (timedBandValues q π b hb C y hBL hBD proj labelRead θ hθ hread))
    (hcaps : ∀ y, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps q π C y hBD proj i a P ≫
        timedBandValues q π b hb C y hBL hBD proj labelRead θ hθ hread)) :
    ∀ y : C.Obj, Nonempty (RegularValues (Higher.regularAttachedPoint k n w) i
      (stepBoundary q π a (Canon.InjectiveReplacement.obj C)) P
      (stepSections q π a (Canon.InjectiveReplacement.obj C) w b hb hstraight H h₀) y) :=
  fun y ↦
    have := hfib y
    ⟨RegularValues.ofTimedBand q π b hb C y hBL hBD proj labelRead θ hθ hread i a P w hstraight H
      h₀ hC hK hevOrigin hcover hinf hM hproj hlabelRead origin hpos (hcompare y) (hcaps y)⟩

end TangleGeneral
