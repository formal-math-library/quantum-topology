import Canon.TangleGeneral.Assembly.Proofs.StepBandValuesFibration
import Canon.TangleGeneral.Assembly.Proofs.StepCapValues
import Canon.TangleGeneral.Values.Proofs.Model

/-!
# Boundary values of the universal caps of a step on their band

A cap on a configuration is universal, taken with the constant path, exactly when each of its
lifts to the parameters of pairs reads, with the constant path, a universal cap in the corner.  So
the values of universal caps on a band are a trivial fibration as soon as, over a pole in each
component, boundaries of caps of the based plane give the configurations, lifts read the carried
caps in the corners, and the value is a weak equivalence on the boundaries with universal caps.

## Main definitions

* `TangleGeneral.fibreValue`: a value on the band, on the configurations over a point.
* `TangleGeneral.straightLifts`: the lifts of configurations before the paths, with constant paths.

## Main results

* `TangleGeneral.preimage_constPathCaps_classesBelow`: the universal caps before the paths.
* `TangleGeneral.rlp_straightCapValues`: **boundary values of universal caps before the paths.**
* `TangleGeneral.rlp_timedBandCaps`: they are those of a step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift fst snd)
open HigherCat HigherTangle HigherBord
open TangleGeneral.Slices (labelPlane SlicedLabel)
open TangleGeneral.Glued
open TangleGeneral.DimensionOne (capped universalFamily familyLabel cappedAt classesBelow)
open TangleGeneral.RegularValues (universalOver)
open TangleGeneral.Descent (Planes singularSpace)
open TangleGeneral.Local (Diagram prism)
open TangleGeneral.Values (shape shapeMap plane basedPlane basedPoint basedPlaneIncl capClasses
  cellRestriction cellBoundary cellCorner outerBase outerBase_le_left constVertex)
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le capPairs)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Values (track)
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace TangleGeneral

section Fibre

variable {Conf T Band V : SSet.{0}} {label : Conf ⟶ T} {p : Band ⟶ T}
  (toBand : pullback label p ⟶ V) {ε : V ⟶ Band} (hband : toBand ≫ ε = pullback.snd label p)
  (a : Band _⦋0⦌)

/-- A value on the band, on the configurations over the parameter of a point. -/
def fibreValue : pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
    pullback ε (SSet.const (X := Δ[0]) a) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const (X := Δ[0]) a)
      (by rw [Category.assoc, SSet.const_comp]; exact pullback.condition) ≫ toBand)
    (pullback.snd _ _) (by rw [Category.assoc, hband, pullback.lift_snd])

/-- It is the value read at the point. -/
theorem bandFibre_fibreValue :
    Values.bandFibre (pullback.condition (f := label) (g := p)).symm a ≫
        fibreValue toBand hband a =
      pullback.map _ _ ε (SSet.const (X := Δ[0]) a) toBand (𝟙 _) (𝟙 _) (by simp [hband])
        (by simp) := by
  refine pullback.hom_ext ?_ ?_
  · simp only [fibreValue, Values.bandFibre, pullback.map, Category.assoc, pullback.lift_fst]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toBand) (pullback.hom_ext ?_ ?_))
    · simp [pullback.lift_fst]
    · simp [pullback.lift_snd, pullback.condition]
  · simp [fibreValue, Values.bandFibre, pullback.map, pullback.lift_snd]

end Fibre

/-- Configurations with caps in some components map to the configurations on the band by a
fibration. -/
theorem fibration_capsOnBand {T Conf Band B K : SSet.{0}} {label : Conf ⟶ T} {p : Band ⟶ T}
    (β : Conf ⟶ B)
    (κ : K ⟶ B) [Fibration κ] (U : Set (SSet.π₀ (pullback β κ : SSet.{0}))) :
    Fibration (pullback.lift (f := label) (g := p)
      (pullback.snd p (familyLabel label β κ U) ≫ (componentsSubcomplex _ U).ι ≫ pullback.fst _ _)
      (pullback.fst _ _)
      (by rw [Category.assoc, Category.assoc]; exact pullback.condition.symm)) := by
  have := Canon.fibration_componentsSubcomplex_ι (pullback β κ : SSet.{0}) U
  have := Canon.fibration_pullback_fst β κ
  let u : universalFamily β κ U ⟶ Conf := (componentsSubcomplex _ U).ι ≫ pullback.fst _ _
  have : Fibration u := inferInstanceAs (Fibration (_ ≫ _))
  refine HigherCat.fibration_of_isPullback (IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback label p) :
      IsPullback (pullback.snd p _) _ u (pullback.fst _ p))
  rw [pullback.lift_snd]
  simpa only [u, Category.assoc, familyLabel] using
    (IsPullback.of_hasPullback p (familyLabel label β κ U)).flip

section Straight

variable {M Y₀ T K S : SSet.{0}} (β : Y₀ ⟶ M) (ρ : Y₀ ⟶ T) (κ : K ⟶ M) (f : S ⟶ T)

/-- The lifts with constant paths. -/
abbrev straightLifts : pullback f (pullback.fst β κ ≫ ρ) ⟶
    pullback f (pullback.fst (pathEndValue β) κ ≫ withPathsFst β ≫ ρ) :=
  pullback.map _ _ _ _ (𝟙 _) (constPathCaps β κ) (𝟙 _) (by simp)
    (by rw [Category.comp_id, constPathCaps_fst_assoc])

variable [SSet.KanComplex M] [SSet.KanComplex Y₀] [Fibration κ] [Fibration f]

/-- **The universal caps before the paths** are those below the classes of the lifts with constant
paths. -/
theorem preimage_constPathCaps_classesBelow
    (E : Set (SSet.π₀ (pullback f (pullback.fst (pathEndValue β) κ ≫ withPathsFst β ≫ ρ) :
      SSet.{0}))) :
    SSet.mapπ₀ (constPathCaps β κ) ⁻¹' classesBelow (pullback.snd f _) E =
      classesBelow (pullback.snd f (pullback.fst β κ ≫ ρ))
        (SSet.mapπ₀ (straightLifts β ρ κ f) ⁻¹' E) := by
  have := kanComplex_withPaths β
  have := Canon.fibration_pullback_fst (pathEndValue β) κ
  have : SSet.KanComplex (capped (pathEndValue β) κ) :=
    isFibrant_of_fibration (pullback.fst (pathEndValue β) κ)
  have := Canon.fibration_pullback_snd f (pullback.fst (pathEndValue β) κ ≫ withPathsFst β ≫ ρ)
  refine DimensionOne.preimage_classesBelow_of_isPullback _ ?_ E
  refine IsPullback.of_right (h₁₂ := pullback.fst f _) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  convert IsPullback.of_hasPullback f (pullback.fst β κ ≫ ρ) using 1
  · exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  · rw [constPathCaps_fst_assoc]

end Straight

section Caps

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 2)}
  (x : NUpleSimplicialSpace.Obj (Canon.InjectiveReplacement.obj C))
  (hf : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj C))
  (hS : IsNFoldSegal (Canon.InjectiveReplacement.obj C))
  (hC : SatisfiesCSS (Canon.InjectiveReplacement.obj C) (Fin.last (j + 1)))
  (hA : ∀ e, IsAdjointable
    (NUpleSimplicialSpace.cells 1 (plane j (Canon.InjectiveReplacement.obj C))) e)

include hA in
/-- **The boundary values of universal caps before the paths** are a trivial fibration over a band
when over a pole in each component the boundaries of caps are, up to a homotopy, the
configurations, lifts read the carried caps in the corners of their constant paths, and the value
is a weak equivalence on the boundaries with universal caps. -/
theorem rlp_straightCapValues {T Conf Y₀ Band VBand S N : SSet.{0}} [SSet.KanComplex Y₀]
    [SSet.KanComplex N] [SSet.KanComplex Band] {ρ₀ : Y₀ ⟶ T}
    {β₀ : Y₀ ⟶ mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)))
      (Canon.InjectiveReplacement.obj C)}
    {label : Conf ⟶ T} [Fibration label] (incl : Conf ⟶ Y₀) (f : S ⟶ T) [Fibration f]
    {p : Band ⟶ T} {εBand : VBand ⟶ Band} [Fibration εBand]
    (toBand : pullback label p ⟶ VBand) [Fibration toBand]
    (hband : toBand ≫ εBand = pullback.snd label p)
    (r : pullback f (pullback.fst (pathEndValue β₀)
          (cellRestriction (Canon.InjectiveReplacement.obj C)) ≫ withPathsFst β₀ ≫ ρ₀) ⟶
      mapSpace (shape pairCorner).toDiagram (plane j (Canon.InjectiveReplacement.obj C)))
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram
      (basedPlane j (Canon.InjectiveReplacement.obj C) x))
    (hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
          (basedPlane j (Canon.InjectiveReplacement.obj C) x) =
      SSet.const (constVertex (shape outerBase).toDiagram
        (basedPoint j (Canon.InjectiveReplacement.obj C) x)))
    (h : ∀ s : Band _⦋0⦌, ∃ s₀ : Band _⦋0⦌, SSet.π₀.mk s₀ = SSet.π₀.mk s ∧
      ∃ (f₀ : N ⟶ pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) s₀)))
        (H : N ⊗ Δ[1] ⟶ mapSpace
          (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)))
          (Canon.InjectiveReplacement.obj C)),
        SSet.ι₀ ≫ H = f₀ ≫ pullback.fst _ _ ≫ incl ≫ β₀ ∧
        SSet.ι₁ ≫ H = cellBoundary g hg ∧
        Canon.IsWeakEquivalence f₀ ∧
        (∀ z₀ : (pullback (f₀ ≫ pullback.fst _ _ ≫ incl ≫ β₀)
            (cellRestriction (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌,
          let w₀ := f₀ ≫ pullback.fst _ _ ≫ incl ≫ β₀
          let κ := cellRestriction (Canon.InjectiveReplacement.obj C)
          let z' := (cappedAt label (incl ≫ β₀) κ (p.app (op ⦋0⦌) s₀) ≫
            pullback.map _ κ β₀ κ incl (𝟙 _) (𝟙 _) (by simp) (by simp)).app (op ⦋0⦌)
            ((pullback.map w₀ κ _ _ f₀ (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)).app _ z₀)
          ∃ (z₁ : (pullback (cellBoundary g hg) κ : SSet.{0}) _⦋0⦌)
            (e : SSet.Edge ((pullback.snd w₀ κ).app _ z₀)
              ((pullback.snd (cellBoundary g hg) κ).app _ z₁)),
          (pullback.fst w₀ κ).app _ z₀ = (pullback.fst (cellBoundary g hg) κ).app _ z₁ ∧
          κ.app _ e.edge = H.app _ (track ((pullback.fst w₀ κ).app _ z₀)) ∧
          (∀ l : (pullback f (pullback.fst β₀ κ ≫ ρ₀) : SSet.{0}) _⦋0⦌,
            (pullback.snd f _).app (op ⦋0⦌) l = z' →
            SSet.π₀.mk (r.app _ ((straightLifts β₀ ρ₀ κ f).app _ l)) =
              SSet.π₀.mk ((mapSpace.postcomp _
                (basedPlaneIncl j (Canon.InjectiveReplacement.obj C) x)).app _
                  ((cellCorner g hg).app _ z₁))) ∧
          ∃ l : (pullback f (pullback.fst β₀ κ ≫ ρ₀) : SSet.{0}) _⦋0⦌,
            (pullback.snd f _).app (op ⦋0⦌) l = z') ∧
        Canon.IsWeakEquivalence ((capPairs g
          (mapSpace.precomp (shapeMap cornerBoundary_le)
            (basedPlane j (Canon.InjectiveReplacement.obj C) x))
          (capClasses (Values.isPlane_basedPlane j x hf hS hC))).ι ≫
          pullback.fst _ _ ≫ f₀ ≫ fibreValue toBand hband s₀)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.lift (f := label) (g := p)
        (pullback.snd p (familyLabel label (incl ≫ β₀)
            (cellRestriction (Canon.InjectiveReplacement.obj C))
            (universalOver incl (SSet.mapπ₀ (constPathCaps β₀
                (cellRestriction (Canon.InjectiveReplacement.obj C))) ⁻¹'
              classesBelow (pullback.snd f _)
                (SSet.mapπ₀ r ⁻¹' capClasses (Values.isPlane_plane hf hS hC))))) ≫
          (componentsSubcomplex _ _).ι ≫ pullback.fst _ _)
        (pullback.fst _ _)
        (by rw [Category.assoc, Category.assoc]; exact pullback.condition.symm) ≫ toBand) := by
  let κ := cellRestriction (Canon.InjectiveReplacement.obj C)
  have : SSet.KanComplex (mapSpace (representableBoundary.{0}
      (HigherCat.cellIndex (j + 2) (j + 2))) (Canon.InjectiveReplacement.obj C)) :=
    mapSpace.kanComplex hf
  have : Fibration (cellRestriction (Canon.InjectiveReplacement.obj C)) :=
    mapSpace.fibration_precomp _ hf
  have key : ∀ U, U = universalOver incl (⋂ _ : Unit, classesBelow
      (pullback.snd f (pullback.fst β₀ κ ≫ ρ₀))
      (SSet.mapπ₀ (straightLifts β₀ ρ₀ κ f ≫ r) ⁻¹'
        capClasses (Values.isPlane_plane hf hS hC))) →
      (MorphismProperty.monomorphisms SSet.{0}).rlp
        (pullback.lift (f := label) (g := p)
          (pullback.snd p (familyLabel label (incl ≫ β₀) κ U) ≫
            (componentsSubcomplex _ _).ι ≫ pullback.fst _ _)
          (pullback.fst _ _)
          (by rw [Category.assoc, Category.assoc]; exact pullback.condition.symm) ≫ toBand) := by
    rintro _ rfl
    let U₀ := universalOver incl (⋂ _ : Unit, classesBelow
      (pullback.snd f (pullback.fst β₀ κ ≫ ρ₀))
      (SSet.mapπ₀ (straightLifts β₀ ρ₀ κ f ≫ r) ⁻¹'
        capClasses (Values.isPlane_plane hf hS hC)))
    let capConf : pullback p (familyLabel label (incl ≫ β₀) κ U₀) ⟶ pullback label p :=
      pullback.lift (pullback.snd _ _ ≫ (componentsSubcomplex _ U₀).ι ≫ pullback.fst _ _)
        (pullback.fst _ _) (by rw [Category.assoc, Category.assoc]; exact pullback.condition.symm)
    have : Fibration capConf := fibration_capsOnBand (incl ≫ β₀) κ U₀
    have := Canon.fibration_pullback_snd label p
    have : Fibration (pullback.fst p (familyLabel label (incl ≫ β₀) κ U₀)) :=
      (pullback.lift_snd _ _ _ : capConf ≫ pullback.snd label p = _) ▸
        inferInstanceAs (Fibration (capConf ≫ pullback.snd label p))
    have : Fibration (capConf ≫ toBand) := inferInstanceAs (Fibration (_ ≫ _))
    refine Values.rlp_capValues_of_cornerLifts x hf hS hC hA (ρ := ρ₀) (β := β₀) incl
      (fun _ : Unit ↦ f) (fun _ ↦ straightLifts β₀ ρ₀ κ f ≫ r) pullback.condition.symm
      (IsPullback.of_hasPullback p _) (capConf := capConf) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) hband g hg fun s ↦ ?_
    obtain ⟨s₀, hs₀, f₀, H, h₀, h₁, hwe, hl, hR⟩ := h s
    refine ⟨s₀, hs₀, f₀, H, _, h₀, h₁, hwe, bandFibre_fibreValue toBand hband s₀,
      fun z₀ ↦ ?_, hR⟩
    obtain ⟨z₁, e, hy, he, hlift, l, hne⟩ := hl z₀
    exact ⟨z₁, e, hy, he, fun _ l' hl' ↦ (NatTrans.comp_app_apply _ r _ l').symm ▸ hlift l' hl',
      (), l, hne⟩
  refine key _ ?_
  rw [Set.iInter_const, preimage_constPathCaps_classesBelow β₀ ρ₀ κ f]
  refine congrArg (fun U ↦ universalOver incl (classesBelow _ U)) ?_
  ext c
  simp only [Set.mem_preimage, SSet.mapπ₀_comp_apply]

end Caps

variable {k m d : ℕ} {T : SSet.{0}} {B₀ : Type} [TopologicalSpace B₀]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B₀)
  (π : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Planes 0 k (m + 1)))
  (b : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, SlicedLabel 0 k (m + 1)))
  (hb : ∀ z, labelPlane 0 k (m + 1) (b z) = π z)
  {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))} (x : C.Obj)
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} (hBL : Band ≤ Lab) (hBD : Band ≤ Disc)
  (proj : (Disc : SSet.{0}) ⟶ T)
  (labelRead : (Lab : SSet.{0}) ⟶ singularSpace (SlicedLabel 0 k (m + 1)))
  (θ : singularSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ⊗ T ≅ (Band : SSet.{0}))
  (hθ : θ.hom ≫ SSet.Subcomplex.homOfLE hBD ≫ proj = snd _ T)
  (hread : SSet.Subcomplex.homOfLE hBL ≫ labelRead =
    θ.inv ≫ bandSimplices (q ≫ extSing.toSing B₀) b)
  (a : elementDegree T ⋙ prism
      (representableBoundary.{0} (HigherCat.cellIndex (k + m + 2) (k + m + 2))) ⟶
    timedBandLabels (n := m + 1) q π)

omit a in
/-- The values on the band lie over it. -/
theorem timedBandValues_snd :
    timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread ≫
        pullback.snd (Descent.proj 0 (truncatedBase (e := k) (n := m + 1) C x))
          ((SSet.Subcomplex.homOfLE hBL ≫ labelRead) ≫
            Descent.singPlanes (labelPlane 0 k (m + 1))) =
      pullback.snd (timedFibreLabel q π C x) (SSet.Subcomplex.homOfLE hBD ≫ proj) :=
  alongBandValues_snd _ π (labelPlane 0 k (m + 1)) b hb _ θ hθ labelRead _ hread _ _

/-- **The boundary values of the universal caps of a step** are a trivial fibration when over a
pole in each component the boundaries of caps are, up to a homotopy, the configurations, lifts
read the carried caps in the corners, and the value is a weak equivalence on boundaries with
universal caps. -/
theorem rlp_timedBandCaps [SSet.KanComplex T] {S : SSet.{0}} (f : S ⟶ T) [Fibration f]
    (r : pullback f (pullback.fst
          (stepBoundary (n := m + 1) q π a (Canon.InjectiveReplacement.obj C))
          (cellRestriction (j := k + m) (Canon.InjectiveReplacement.obj C)) ≫
        stepLabel (n := m + 1) q π a (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace (shape pairCorner).toDiagram (plane (k + m) (Canon.InjectiveReplacement.obj C)))
    (hC : IsTangleTarget k C) {N : SSet.{0}} [SSet.KanComplex N]
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram
      (basedPlane (k + m) (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x)))
    (hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
          (basedPlane (k + m) (Canon.InjectiveReplacement.obj C)
            (imageObj (Canon.InjectiveReplacement.unit C) x)) =
      SSet.const (constVertex (shape outerBase).toDiagram
        (basedPoint (k + m) (Canon.InjectiveReplacement.obj C)
          (imageObj (Canon.InjectiveReplacement.unit C) x))))
    (h : ∀ s : (Band : SSet.{0}) _⦋0⦌, ∃ s₀ : (Band : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk s₀ = SSet.π₀.mk s ∧
      ∃ (f₀ : N ⟶ pullback (timedFibreLabel (n := m + 1) q π C x) (SSet.const (X := Δ[0])
            ((SSet.Subcomplex.homOfLE hBD ≫ proj).app (op ⦋0⦌) s₀)))
        (H : N ⊗ Δ[1] ⟶ mapSpace
          (representableBoundary.{0} (HigherCat.cellIndex (k + m + 2) (k + m + 2)))
          (Canon.InjectiveReplacement.obj C)),
        SSet.ι₀ ≫ H = f₀ ≫ pullback.fst _ _ ≫ timedFibreι (n := m + 1) q π C x ≫
            straightValue (n := m + 1) q π a (Canon.InjectiveReplacement.obj C) ∧
        SSet.ι₁ ≫ H = cellBoundary g hg ∧
        Canon.IsWeakEquivalence f₀ ∧
        (∀ z₀ : (pullback (f₀ ≫ pullback.fst _ _ ≫ timedFibreι (n := m + 1) q π C x ≫
              straightValue (n := m + 1) q π a (Canon.InjectiveReplacement.obj C))
            (cellRestriction (j := k + m) (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌,
          let β₀ := straightValue (n := m + 1) q π a (Canon.InjectiveReplacement.obj C)
          let ρ₀ := timedBandLabel (n := m + 1) q π (Canon.InjectiveReplacement.obj C)
          let incl := timedFibreι (n := m + 1) q π C x
          let w₀ := f₀ ≫ pullback.fst _ _ ≫ incl ≫ β₀
          let κ := cellRestriction (j := k + m) (Canon.InjectiveReplacement.obj C)
          let z' := (cappedAt (timedFibreLabel (n := m + 1) q π C x) (incl ≫ β₀) κ
              ((SSet.Subcomplex.homOfLE hBD ≫ proj).app (op ⦋0⦌) s₀) ≫
            pullback.map _ κ β₀ κ incl (𝟙 _) (𝟙 _) (by simp) (by simp)).app (op ⦋0⦌)
            ((pullback.map w₀ κ _ _ f₀ (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)).app _ z₀)
          ∃ (z₁ : (pullback (cellBoundary g hg) κ : SSet.{0}) _⦋0⦌)
            (e : SSet.Edge ((pullback.snd w₀ κ).app _ z₀)
              ((pullback.snd (cellBoundary g hg) κ).app _ z₁)),
          (pullback.fst w₀ κ).app _ z₀ = (pullback.fst (cellBoundary g hg) κ).app _ z₁ ∧
          κ.app _ e.edge = H.app _ (track ((pullback.fst w₀ κ).app _ z₀)) ∧
          (∀ l : (pullback f (pullback.fst β₀ κ ≫ ρ₀) : SSet.{0}) _⦋0⦌,
            (pullback.snd f _).app (op ⦋0⦌) l = z' →
            SSet.π₀.mk (r.app _ ((straightLifts β₀ ρ₀ κ f).app _ l)) =
              SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl (k + m)
                (Canon.InjectiveReplacement.obj C)
                (imageObj (Canon.InjectiveReplacement.unit C) x))).app _
                  ((cellCorner g hg).app _ z₁))) ∧
          ∃ l : (pullback f (pullback.fst β₀ κ ≫ ρ₀) : SSet.{0}) _⦋0⦌,
            (pullback.snd f _).app (op ⦋0⦌) l = z') ∧
        Canon.IsWeakEquivalence ((capPairs g
          (mapSpace.precomp (shapeMap cornerBoundary_le)
            (basedPlane (k + m) (Canon.InjectiveReplacement.obj C)
              (imageObj (Canon.InjectiveReplacement.unit C) x)))
          (capClasses (Values.isPlane_basedPlane (k + m)
            (imageObj (Canon.InjectiveReplacement.unit C) x)
            (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hC.kanComplex d.unop)
            hC.replacement.isNFoldSegal (hC.replacement.satisfiesCSS (Fin.last (k + m + 1))
              (Nat.le_add_right k (m + 1)))))).ι ≫
          pullback.fst _ _ ≫ f₀ ≫
            fibreValue (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)
              (timedBandValues_snd q π b hb x hBL hBD proj labelRead θ hθ hread) s₀)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps q π C x hBD proj (representableBoundaryι _) a
          (classesBelow (pullback.snd f _) (SSet.mapπ₀ r ⁻¹' capClasses
            (Values.plane_replacement (j := k + m) hC (Nat.le_add_right k (m + 1))).1)) ≫
        timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d ↦ hC.kanComplex d.unop
  have hf := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  have hT := Local.isTarget_replacement hC.isNFoldSegal.1 hK
  have := fibration_timedFibreLabel q π C x hC.isNFoldSegal.1 hK
  have := fibration_timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread
    hC.isNFoldSegal.1 hK
  have := Descent.fibration_proj 0 (truncatedBase (e := k) (n := m + 1) C x) hT.appendZero
  have : Fibration (pullback.snd (Descent.proj 0 (truncatedBase (e := k) (n := m + 1) C x))
      ((SSet.Subcomplex.homOfLE hBL ≫ labelRead) ≫ Descent.singPlanes (labelPlane 0 k (m + 1)))) :=
    Canon.fibration_pullback_snd _ _
  have := HigherCat.kanComplex_tensor
    (singularSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) T
  have : SSet.KanComplex (Band : SSet.{0}) := HigherCat.kanComplex_of_isIso θ.inv
  let Z := Canon.InjectiveReplacement.obj C
  have := mapSpace.kanComplex (X := IntN (k + (m + 1 + 1))) hf
  have := HigherCat.kanComplex_tensor T (mapSpace (IntN (k + (m + 1 + 1))) Z)
  have := fibration_timedBandLabel_timedBandRestrict q π Z hT
  have : SSet.KanComplex (timedBandSpace q π Z) :=
    isFibrant_of_fibration (lift (timedBandLabel q π Z) (timedBandRestrict q π Z))
  exact rlp_straightCapValues (j := k + m) (imageObj (Canon.InjectiveReplacement.unit C) x) hf
    hC.replacement.isNFoldSegal
    (hC.replacement.satisfiesCSS (Fin.last (k + m + 1)) (Nat.le_add_right k (m + 1)))
    (Values.plane_replacement (j := k + m) hC (Nat.le_add_right k (m + 1))).2
    (timedFibreι q π C x) f
    (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)
    (timedBandValues_snd q π b hb x hBL hBD proj labelRead θ hθ hread) r g hg h

end TangleGeneral
