import Canon.TangleGeneral.Assembly.Proofs.StepBase
import Canon.TangleGeneral.Glued.Proofs.Twisted.Discs

/-!
# Values over an object from sections twisted along the labels

Over an object let the maps without critical points be read, up to weak equivalences, as theories
and these as the sections of a fibration over the regular labels, compatibly with the sections of
configurations over the labels of the extrema, which are read on the band of their boundary
spheres by a weak equivalence.  If the discs over the extremal labels glue with the regular
labels to a weakly contractible space and the boundary values of universal caps form a trivial
fibration at every point of the band, these are values as the base of a step needs: the value at
the label of the origin is a weak equivalence on the glued values, as the theories at a point map
by weak equivalences to the fibre there and to the pointed maps out of the cell.

## Main definitions

* `TangleGeneral.RegularValues.ofTwisted`: the values.

## Main results

* `TangleGeneral.RegularValues.isWeakEquivalence_glued_of_values`: glued values read on the maps.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open Canon (mapSpace componentsSubcomplex)
open HigherCat (NUpleSimplicialSpace)
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceMap sectionSpaceRestrict
  sectionEval)
open TangleGeneral.DimensionOne (constFibre constFibreι constFibreMap capped universalFamily
  familyLabel kanComplex_constFibre)
open TangleGeneral.Local (Diagram)

noncomputable section

namespace TangleGeneral.RegularValues

/-- Glued values are those of the maps with a section: when the values `F` of sections are only a
weak equivalence, the values of maps must restrict by a fibration. -/
theorem isWeakEquivalence_glued_of_values {X S S' M N Φ : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex S] [SSet.KanComplex N] (v : X ⟶ S) (a : S' ⟶ S)
    [Fibration a] {F : S ⟶ N} (hF : Canon.IsWeakEquivalence F) (r : M ⟶ N) [Fibration r]
    {ev : X ⟶ M} (hev : Canon.IsWeakEquivalence ev) (w : v ≫ F = ev ≫ r) {g : M ⟶ Φ}
    (h : Canon.IsWeakEquivalence (pullback.fst r (a ≫ F) ≫ g)) :
    Canon.IsWeakEquivalence (pullback.fst v a ≫ ev ≫ g) := by
  let u : X ⟶ pullback r F := pullback.lift ev v w.symm
  have hu : Canon.IsWeakEquivalence u := (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isPullback hF (IsPullback.of_hasPullback r F))).1
      (by rwa [pullback.lift_fst])
  have := Canon.fibration_pullback_snd r F
  have : SSet.KanComplex (pullback r F : SSet.{0}) := isFibrant_of_fibration (pullback.snd r F)
  have := Canon.fibration_pullback_fst (pullback.snd r F) a
  let q : pullback v a ⟶ pullback (pullback.snd r F) a :=
    pullback.map _ _ _ _ u (𝟙 S') (𝟙 S) (by simp [u, pullback.lift_snd]) (by simp)
  have hq : Canon.IsWeakEquivalence q := by
    refine Canon.IsWeakEquivalence.of_isPullback hu (p := pullback.fst _ a)
      (c := pullback.fst v a) (IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
        (IsPullback.of_hasPullback (pullback.snd r F) a).flip)
    simpa [q, u, pullback.map, pullback.lift_snd] using (IsPullback.of_hasPullback v a).flip
  have sq := (IsPullback.of_hasPullback (pullback.snd r F) a).paste_horiz
    (IsPullback.of_hasPullback r F)
  have key := (hq.comp (.of_isIso sq.isoPullback.hom)).comp h
  simpa [q, u, pullback.map, pullback.lift_fst_assoc] using key

/-- Sections are carried along Kan fibrations over the base by Kan fibrations. -/
theorem _root_.TangleGeneral.Glued.fibration_sectionSpaceMap {T W W' : SSet.{0}} {π : W' ⟶ T}
    {ρ : W ⟶ T} (a : W' ⟶ W)
    [Fibration a] (ha : a ≫ ρ = π) : Fibration (sectionSpaceMap a ha) := by
  have sq : IsPullback (sectionSpaceι π) (sectionSpaceMap a ha) ((CategoryTheory.ihom T).map a)
      (sectionSpaceι ρ) := by
    simpa using (Glued.isPullback_sectionSpace (f := 𝟙 W) (κ := a) (c := 𝟙 W')
      (IsPullback.of_vert_isIso ⟨by simp⟩) ha).flip
  exact HigherCat.fibration_of_isPullback sq

variable {N : ℕ} {C : NUpleSimplicialSpace.{0} N} {A₀ B₀ B R Q L : Diagram N} {T Y : SSet.{0}}
  {a : B₀ ⟶ A₀} {b : B₀ ⟶ B} {p : pushout a b ⟶ R} {i : Q ⟶ L} {ρ : Y ⟶ T}
  {β : Y ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C)}
  {P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))))}
  {v : mapSpace R (Canon.InjectiveReplacement.obj C) ⟶ sectionSpace ρ} {x : C.Obj}
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} {V VBand Conf ConfBand : SSet.{0}}

/-- The universal capped configurations over the object. -/
abbrev universalOver (incl : Conf ⟶ Y)
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))))) :
    Set (SSet.π₀ (capped (incl ≫ β) (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))) :=
  SSet.mapπ₀ (pullback.map (incl ≫ β) (mapSpace.precomp i _) β (mapSpace.precomp i _)
    incl (𝟙 _) (𝟙 _) (by simp) (by simp)) ⁻¹' P

/-- **Values from twisted sections.** `label` and `incl` are the configurations over the object,
`ε` the twisted values over the regular labels, `εBand` their part over the band, `toBand` the
values of configurations there, `reading` the theories `Th` of the maps, `φ` their sections,
`toPoint` their restriction to the theories `Pt` at a point, which `toFibre` and `toCell` take to
the fibre at the label of the origin and to the pointed maps out of the cell, and `hcaps` the
boundary values of universal caps: a trivial fibration over the band. -/
def ofTwisted [Mono i] [Mono (pushout.inl a b ≫ p)] [SSet.KanComplex T]
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    {label : Conf ⟶ T} [Fibration label] (incl : Conf ⟶ Y) (hincl : incl ≫ ρ = label)
    (sections : constFibre (pushout.inl a b ≫ p) x ⟶ sectionSpace label)
    (hsections : sections ≫ sectionSpaceMap incl hincl =
      constFibreι (pushout.inl a b ≫ p) x ≫ v)
    (hBL : Band ≤ Lab) (hBD : Band ≤ Disc) (hcover : Lab ⊔ Disc = ⊤) (hinf : Lab ⊓ Disc ≤ Band)
    (hM : HigherCat.IsWeakEquivalence (toUnit M)) (proj : (Disc : SSet.{0}) ⟶ T)
    (hproj : Canon.IsWeakEquivalence proj) (ε : V ⟶ (Lab : SSet.{0})) [Fibration ε]
    {εBand : VBand ⟶ (Band : SSet.{0})} {bV : VBand ⟶ V}
    (sqV : IsPullback εBand bV (SSet.Subcomplex.homOfLE hBL) ε)
    {labelBand : ConfBand ⟶ (Band : SSet.{0})} {bConf : ConfBand ⟶ Conf}
    (sqConf : IsPullback labelBand bConf (SSet.Subcomplex.homOfLE hBD ≫ proj) label)
    (toBand : ConfBand ⟶ VBand) (hband : toBand ≫ εBand = labelBand)
    (hF : Canon.IsWeakEquivalence (sectionSpaceRestrict sqConf ≫ sectionSpaceMap toBand hband))
    {Th : SSet.{0}} (reading : constFibre (pushout.inl a b ≫ p) x ⟶ Th)
    (hreading : Canon.IsWeakEquivalence reading) (φ : Th ⟶ sectionSpace ε)
    (hφ : Canon.IsWeakEquivalence φ)
    (hrestrict : sections ≫ sectionSpaceRestrict sqConf ≫ sectionSpaceMap toBand hband =
      reading ≫ φ ≫ sectionSpaceRestrict sqV)
    (origin : (Lab : SSet.{0}) _⦋0⦌) {Pt : SSet.{0}} (toPoint : Th ⟶ Pt)
    (toFibre : Pt ⟶ pullback ε (SSet.const (X := Δ[0]) origin))
    (htoFibre : Canon.IsWeakEquivalence toFibre)
    (hpoint : φ ≫ sectionEval ε origin = toPoint ≫ toFibre)
    (toCell : Pt ⟶ constFibre b x) (htoCell : Canon.IsWeakEquivalence toCell)
    (horigin : reading ≫ toPoint ≫ toCell = constFibreMap (g := pushout.inl a b ≫ p)
      (g' := b) a (pushout.inr a b ≫ p)
      (by rw [← Category.assoc, ← pushout.condition, Category.assoc]) x)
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
    RegularValues p i β P v x where
  configurations := Conf
  label := label
  incl := incl
  incl_label := hincl
  sections := sections
  sections_incl := hsections
  values := constFibre (pushout.inl a b ≫ p) x
  sectionValues := sectionSpace label
  kanComplex_values := kanComplex_constFibre (x := x) hC _
  kanComplex_sectionValues := Glued.kanComplex_sectionSpace label
  toSectionValues := 𝟙 _
  rlp_toSectionValues := MorphismProperty.rlp_of_isIso _ _
  toValues := 𝟙 _
  isWeakEquivalence_toValues := .of_isIso _
  restrict := sections
  toValues_restrict := by simp
  valueAt := reading ≫ toPoint ≫ toCell
  toValues_valueAt := (Category.id_comp _).trans horigin
  isWeakEquivalence_glued := by
    have hZ := Canon.InjectiveReplacement.isInjectivelyFibrant hC
    have := Canon.mapSpace.fibration_precomp i hZ
    have := Canon.fibration_componentsSubcomplex_ι _ (universalOver incl P)
    have := Canon.fibration_pullback_fst (incl ≫ β)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))
    have : Fibration (familyLabel label (incl ≫ β)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) (universalOver incl P)) :=
      inferInstance
    let cap : universalFamily (incl ≫ β) (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))
        (universalOver incl P) ⟶ Conf :=
      (componentsSubcomplex (capped (incl ≫ β) (mapSpace.precomp i _)) (universalOver incl P)).ι ≫
        pullback.fst _ _
    have : Fibration cap := inferInstanceAs (Fibration (_ ≫ _))
    have := Glued.fibration_sectionSpaceMap cap (π := familyLabel label (incl ≫ β)
      (mapSpace.precomp i _) (universalOver incl P)) (ρ := label) (Category.assoc _ _ _)
    have := kanComplex_constFibre (x := x) hC (pushout.inl a b ≫ p)
    have := Glued.kanComplex_sectionSpace ε
    have := Glued.kanComplex_sectionSpace label
    have : Fibration εBand := HigherCat.fibration_of_isPullback sqV.flip
    have := Glued.kanComplex_sectionSpace εBand
    have := Glued.fibration_sectionSpaceRestrict sqV
    have h := isWeakEquivalence_glued_of_values sections (sectionSpaceMap cap _) hF
      (sectionSpaceRestrict sqV) (hreading.comp hφ) (by rw [Category.assoc]; exact hrestrict)
      (Glued.isWeakEquivalence_pullback_sectionSpaceMap hBL hBD hcover hinf hM proj hproj
        ε _ sqV sqCap sqConf cap (Category.assoc _ _ _) toBand hband capConf hcapConf hcapConf'
        hcaps origin)
    rw [Category.assoc, hpoint] at h
    simp only [← Category.assoc] at h ⊢
    have h' := ((Canon.IsWeakEquivalence.comp_iff_left htoFibre).1 h).comp htoCell
    exact h'

end TangleGeneral.RegularValues
