import Canon.TangleGeneral.Assembly.Proofs.StepCapClasses

/-!
# Values of the universal configurations on a band

A step chooses the configurations with a cap all of whose lifts to the parameters of the pairs
read universal caps in the corner.  When over a pole of each component of a band the configurations
are the boundaries of the caps of the based plane, every lift reads the cap in its corner, and the
value is a weak equivalence on boundaries with a universal cap, the values of the chosen
configurations are a trivial fibration over the band.

## Main definitions

* `TangleGeneral.Values.cellRestriction X`: restriction from the cell to its boundary.

## Main results

* `TangleGeneral.Values.rlp_capValues_of_cornerLifts`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open MonoidalCategory
open CobordismGeneral.Values (mk_mem_homotopyClasses_iff track)
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le capPairs)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.DimensionOne (capped universalFamily familyLabel cappedAt classesBelow)
open TangleGeneral.RegularValues (universalOver)

noncomputable section

namespace TangleGeneral.Values

/-- Maps out of the top cell restricted to its boundary. -/
abbrev cellRestriction {j : ℕ} (X : Local.Diagram (j + 2)) :=
  mapSpace.precomp (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 2)}
  (x : NUpleSimplicialSpace.Obj (Canon.InjectiveReplacement.obj C))
  (hf : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj C))
  (hS : IsNFoldSegal (Canon.InjectiveReplacement.obj C))
  (hC : SatisfiesCSS (Canon.InjectiveReplacement.obj C) (Fin.last (j + 1)))
  (hA : ∀ e, IsAdjointable
    (NUpleSimplicialSpace.cells 1 (plane j (Canon.InjectiveReplacement.obj C))) e)

include hA in
/-- **Values of the universal configurations** are a trivial fibration over a band when over a
pole in each component the boundaries are, up to a homotopy, configurations, all lifts read the
carried cap in the corner, and the value is a weak equivalence on boundaries with universal caps. -/
theorem rlp_capValues_of_cornerLifts {T Conf Y Band VBand CapBand ConfBand N : SSet.{0}}
    [SSet.KanComplex Y] [SSet.KanComplex N] [SSet.KanComplex Band]
    [Fibration (cellRestriction (Canon.InjectiveReplacement.obj C))] {ρ : Y ⟶ T}
    {β : Y ⟶ mapSpace (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)))
      (Canon.InjectiveReplacement.obj C)}
    {label : Conf ⟶ T} [Fibration label] (incl : Conf ⟶ Y) {ι : Type*} {S : ι → SSet.{0}}
    (f : ∀ a, S a ⟶ T) [∀ a, Fibration (f a)]
    (corner : ∀ a, pullback (f a)
        (pullback.fst β (cellRestriction (Canon.InjectiveReplacement.obj C)) ≫ ρ) ⟶
      mapSpace (shape pairCorner).toDiagram (plane j (Canon.InjectiveReplacement.obj C)))
    {εBand : VBand ⟶ Band} [Fibration εBand] {p : Band ⟶ T} {labelBand : ConfBand ⟶ Band}
    {bConf : ConfBand ⟶ Conf} (hConf : labelBand ≫ p = bConf ≫ label)
    {capLabel : CapBand ⟶ Band} [Fibration capLabel]
    {bCap : CapBand ⟶ universalFamily (incl ≫ β)
      (cellRestriction (Canon.InjectiveReplacement.obj C))
      (universalOver incl (⋂ a, classesBelow (pullback.snd (f a) _)
        (SSet.mapπ₀ (corner a) ⁻¹' capClasses (isPlane_plane hf hS hC))))}
    (sqCap : IsPullback capLabel bCap p
      (familyLabel label (incl ≫ β) (cellRestriction (Canon.InjectiveReplacement.obj C)) _))
    {capConf : CapBand ⟶ ConfBand} (hcap : capConf ≫ labelBand = capLabel)
    (hcap' : capConf ≫ bConf = bCap ≫
      (componentsSubcomplex (capped (incl ≫ β)
        (cellRestriction (Canon.InjectiveReplacement.obj C))) _).ι ≫
        pullback.fst _ _)
    {toBand : ConfBand ⟶ VBand} (hband : toBand ≫ εBand = labelBand)
    [Fibration (capConf ≫ toBand)]
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram
      (basedPlane j (Canon.InjectiveReplacement.obj C) x))
    (hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
          (basedPlane j (Canon.InjectiveReplacement.obj C) x) =
      SSet.const (constVertex (shape outerBase).toDiagram
        (basedPoint j (Canon.InjectiveReplacement.obj C) x)))
    (h : ∀ s : Band _⦋0⦌, ∃ a : Band _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk s ∧
      ∃ (f' : N ⟶ pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)))
        (H : N ⊗ Δ[1] ⟶ mapSpace
          (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)))
          (Canon.InjectiveReplacement.obj C))
        (v : pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
          pullback εBand (SSet.const (X := Δ[0]) a)),
        SSet.ι₀ ≫ H =
            f' ≫ pullback.fst label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ≫ incl ≫ β ∧
        SSet.ι₁ ≫ H = cellBoundary g hg ∧
        Canon.IsWeakEquivalence f' ∧
        bandFibre hConf a ≫ v = pullback.map _ _ εBand (SSet.const (X := Δ[0]) a) toBand
            (𝟙 _) (𝟙 _) (by simp [hband]) (by simp) ∧
        (∀ z₀ : (pullback (f' ≫ pullback.fst label
              (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ≫ incl ≫ β)
            (cellRestriction (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌,
          let z' := (cappedAt label (incl ≫ β) (cellRestriction (Canon.InjectiveReplacement.obj C))
              (p.app (op ⦋0⦌) a) ≫
            pullback.map (incl ≫ β) (cellRestriction (Canon.InjectiveReplacement.obj C)) β
              (cellRestriction (Canon.InjectiveReplacement.obj C)) incl (𝟙 _) (𝟙 _) (by simp)
              (by simp)).app (op ⦋0⦌)
            ((pullback.map (f' ≫ pullback.fst label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ≫
                incl ≫ β) _ _ _ f' (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)).app _ z₀)
          let w₀ := f' ≫ pullback.fst label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ≫ incl ≫ β
          let κ := cellRestriction (Canon.InjectiveReplacement.obj C)
          ∃ (z₁ : (pullback (cellBoundary g hg) κ : SSet.{0}) _⦋0⦌)
            (e : SSet.Edge ((pullback.snd w₀ κ).app _ z₀)
              ((pullback.snd (cellBoundary g hg) κ).app _ z₁)),
          (pullback.fst w₀ κ).app _ z₀ = (pullback.fst (cellBoundary g hg) κ).app _ z₁ ∧
          κ.app _ e.edge = H.app _ (track ((pullback.fst w₀ κ).app _ z₀)) ∧
          (∀ i (l : (pullback (f i) (pullback.fst β
              (cellRestriction (Canon.InjectiveReplacement.obj C)) ≫ ρ) : SSet.{0}) _⦋0⦌),
            (pullback.snd (f i) _).app (op ⦋0⦌) l = z' →
            SSet.π₀.mk ((corner i).app _ l) =
              SSet.π₀.mk ((mapSpace.postcomp _
                (basedPlaneIncl j (Canon.InjectiveReplacement.obj C) x)).app _
                  ((cellCorner g hg).app _ z₁))) ∧
          ∃ i, ∃ l : (pullback (f i) (pullback.fst β
              (cellRestriction (Canon.InjectiveReplacement.obj C)) ≫ ρ) : SSet.{0}) _⦋0⦌,
            (pullback.snd (f i) _).app (op ⦋0⦌) l = z') ∧
        Canon.IsWeakEquivalence ((capPairs g
          (mapSpace.precomp (shapeMap cornerBoundary_le)
            (basedPlane j (Canon.InjectiveReplacement.obj C) x))
          (capClasses (isPlane_basedPlane j x hf hS hC))).ι ≫ pullback.fst _ _ ≫ f' ≫ v)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (capConf ≫ toBand) := by
  have := mapSpace.kanComplex hf
    (X := HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)))
  refine rlp_capValues_of_capPairs g hg hf (isPlane_basedPlane j x hf hS hC).fibrant hConf sqCap
    hcap hcap' hband (capClasses (isPlane_basedPlane j x hf hS hC)) fun s ↦ ?_
  obtain ⟨a, ha, f', H, v, h₀, h₁, hwe, hv, hl, hR⟩ := h s
  refine ⟨a, ha, f', H, v, h₀, h₁, hwe, hv, fun c ↦ ?_, hR⟩
  obtain ⟨z₀, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨z₁, e, hy, he, hlift, hne⟩ := hl z₀
  rw [mk_mem_homotopyClasses_iff h₀ h₁ _ e hy he, SSet.mapπ₀_mk,
    Set.mem_preimage (s := capClasses _), SSet.mapπ₀_mk]
  refine mem_universalAt_iff_mem_capClasses incl f hf hS hC hA corner (p.app (op ⦋0⦌) a) ?_ _
    hlift hne
  rw [← NatTrans.comp_app_apply, cellCorner_outerBase g hg]
  exact ((ConcreteCategory.congr_hom (SSet.const_app _ (op ⦋0⦌)) z₁)).trans
    ((congrArg (fun t ↦ (mapSpace (shape outerBase).toDiagram
      (basedPlane j (Canon.InjectiveReplacement.obj C) x)).map t _)
        (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans (Functor.map_id_apply _ _ _))

end TangleGeneral.Values

end
