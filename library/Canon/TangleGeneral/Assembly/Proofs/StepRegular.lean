import Canon.TangleGeneral.Assembly.Proofs.RegularCell
import Canon.TangleGeneral.Assembly.Proofs.RegularDescent
import Canon.TangleGeneral.Assembly.Proofs.RegularPartFibre
import Canon.TangleGeneral.Assembly.Proofs.StepBottom
import Canon.TangleGeneral.Assembly.Proofs.StepTwisted
import Canon.TangleGeneral.Descent.Proofs.Fibration
import Canon.TangleGeneral.Targets.Proofs.Locality

/-!
# Values over an object from the theories without critical points

Over an object the theories on the bottom of the filtration are theories on labelled slices in
the truncation, and their readings on the labels are their values.  The value at the framed point
is a weak equivalence when evaluation at the origin is one in the dimension of the slices.  So
configurations over the labels of the caps, whose values on a band are those of the theories
there, give values over the object as the base of a step needs, with a part weakly equivalent to
the singular simplices of all labels as regular part.

## Main definitions

* `TangleGeneral.RegularValues.ofRegularTheories`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open Canon (mapSpace componentsSubcomplex)
open HigherCat HigherTangle HigherBord
open TangleGeneral.Slices (labelPlane SlicedLabel)
open TangleGeneral.Glued (sectionSpace sectionSpaceMap sectionSpaceRestrict)
open TangleGeneral.DimensionOne (constFibre constFibreι capped universalFamily familyLabel)
open TangleGeneral.Local (Diagram)

noncomputable section

namespace TangleGeneral.RegularValues

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + (n + 1))} (w : Higher.Mark k n)
  {Q L : Diagram (k + (n + 1))} {T Y : SSet.{0}} {i : Q ⟶ L} [Mono i] {ρ : Y ⟶ T}
  {β : Y ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C)}
  {P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))))}
  {v : mapSpace (Higher.markedPart k n 0).toDiagram (Canon.InjectiveReplacement.obj C) ⟶
    sectionSpace ρ} {x : C.Obj}
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} {VBand Conf ConfBand : SSet.{0}}

/-- **Values from regular theories.**  `labelRead` reads the regular part as singular simplices
of the labels of slices; the values over it are those of the theories on simplices of planes in
the truncation.  The other inputs are those of `ofTwisted`: the configurations, their values on
the band, and the boundary values of universal caps. -/
def ofRegularTheories [SSet.KanComplex T] (hC : IsTangleTarget k C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hevOrigin : EvOriginEquivalence k n)
    {label : Conf ⟶ T} [Fibration label] (incl : Conf ⟶ Y) (hincl : incl ≫ ρ = label)
    (sections : constFibre (C := C) (pushout.inl _ _ ≫ Higher.regularAttachedPoint k n w) x ⟶
      sectionSpace label)
    (hsections : sections ≫ sectionSpaceMap incl hincl =
      constFibreι (pushout.inl _ _ ≫ Higher.regularAttachedPoint k n w) x ≫ v)
    (hBL : Band ≤ Lab) (hBD : Band ≤ Disc) (hcover : Lab ⊔ Disc = ⊤) (hinf : Lab ⊓ Disc ≤ Band)
    (hM : HigherCat.IsWeakEquivalence (toUnit M)) (proj : (Disc : SSet.{0}) ⟶ T)
    (hproj : Canon.IsWeakEquivalence proj)
    (labelRead : (Lab : SSet.{0}) ⟶ Descent.singularSpace (SlicedLabel 0 k n))
    (hlabelRead : Canon.IsWeakEquivalence labelRead)
    (origin : (Lab : SSet.{0}) _⦋0⦌) (hpos : labelRead.app _ origin = originVertex k n)
    {εBand : VBand ⟶ (Band : SSet.{0})}
    {bV : VBand ⟶ pullback (pullback.snd (Descent.proj 0 (truncatedBase (e := k) (n := n) C x))
      (Descent.singPlanes (labelPlane 0 k n))) labelRead}
    (sqV : IsPullback εBand bV (SSet.Subcomplex.homOfLE hBL)
      (partValues (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead))
    {labelBand : ConfBand ⟶ (Band : SSet.{0})} {bConf : ConfBand ⟶ Conf}
    (sqConf : IsPullback labelBand bConf (SSet.Subcomplex.homOfLE hBD ≫ proj) label)
    (toBand : ConfBand ⟶ VBand) (hband : toBand ≫ εBand = labelBand)
    (hF : Canon.IsWeakEquivalence (sectionSpaceRestrict sqConf ≫ sectionSpaceMap toBand hband))
    (hrestrict : sections ≫ sectionSpaceRestrict sqConf ≫ sectionSpaceMap toBand hband =
      Higher.bottomLabelled w C x ≫
        partReading (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead ≫
          sectionSpaceRestrict sqV)
    {CapBand : SSet.{0}} {capLabel : CapBand ⟶ (Band : SSet.{0})}
    {bCap : CapBand ⟶ universalFamily (incl ≫ β)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) (universalOver incl P)}
    (sqCap : IsPullback capLabel bCap (SSet.Subcomplex.homOfLE hBD ≫ proj)
      (familyLabel label (incl ≫ β) (mapSpace.precomp i _) (universalOver incl P)))
    (capConf : CapBand ⟶ ConfBand) (hcapConf : capConf ≫ labelBand = capLabel)
    (hcapConf' : capConf ≫ bConf = bCap ≫ (componentsSubcomplex (capped (incl ≫ β)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))) (universalOver incl P)).ι ≫
        pullback.fst _ _)
    (hcaps : (MorphismProperty.monomorphisms SSet.{0}).rlp (capConf ≫ toBand)) :
    RegularValues (Higher.regularAttachedPoint k n w) i β P v x := by
  have hS := hC.isNFoldSegal.1
  have := Descent.fibration_proj 0 (truncatedBase (e := k) (n := n) C x)
    (Local.isTarget_replacement hS hK).appendZero
  have := fibration_partValues (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead
  have := Higher.mono_inl_regularAttachedPoint (k := k) (n := n) w
  exact ofTwisted hK incl hincl sections hsections hBL hBD hcover hinf hM proj hproj
    (partValues (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead) sqV sqConf
    toBand hband hF (Higher.bottomLabelled w C x)
    (Higher.isWeakEquivalence_bottomLabelled w C x hS hK)
    (partReading (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead)
    (isWeakEquivalence_partReading _ _ _ hlabelRead ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_reading_truncatedBase hK hC.isNFoldSegal x))) hrestrict origin
    (regularToPoint C x) (partToFibre C x labelRead origin hpos)
    (isWeakEquivalence_partToFibre C x labelRead origin hpos
      (isWeakEquivalence_reading_originPlanes hK hC.isNFoldSegal x))
    (partReading_sectionEval C x labelRead origin hpos) (regularToCell C x)
    (isWeakEquivalence_regularToCell C x hevOrigin hC.replacement hK)
    (Higher.bottomLabelled_toCell w C x) sqCap capConf hcapConf hcapConf' hcaps

end TangleGeneral.RegularValues
