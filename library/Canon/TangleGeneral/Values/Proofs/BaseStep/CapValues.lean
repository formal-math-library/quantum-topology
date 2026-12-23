import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.TangleGeneral.Assembly.Proofs.StepCaps
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFibre

/-!
# Values of universal caps on a band from pairs with universal caps over one of its points

Universal caps pulled back to a band lie over one of its points as the configurations at its
label with a chosen cap.  So their values form a trivial fibration as soon as, over one point in
each component of the band, the value is a weak equivalence on these components.  And it is one
when it is on the pairs of a boundary and a universal cap which these configurations read.

## Main results

* `TangleGeneral.Values.rlp_capValues_of_fibre`: the reduction to one point.
* `TangleGeneral.Values.isWeakEquivalence_components_of_capPairs`: the transport from pairs.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs)
open Canon (componentsSubcomplex componentsLift)
open TangleGeneral.DimensionOne (capped universalFamily familyLabel cappedAt)

noncomputable section

namespace TangleGeneral.Values

variable {T Conf B K : SSet.{0}} {label : Conf ⟶ T} {β : Conf ⟶ B} {κ : K ⟶ B}
  {P : Set (SSet.π₀ (capped β κ))} {Band VBand CapBand ConfBand : SSet.{0}} {j : Band ⟶ T}

/-- The configurations with a cap at a label are those over it. -/
theorem isPullback_cappedAt (t : T _⦋0⦌) :
    IsPullback (cappedAt label β κ t)
      (pullback.fst (pullback.fst label (SSet.const (X := Δ[0]) t) ≫ β) κ ≫ pullback.snd _ _)
      (pullback.fst β κ ≫ label) (SSet.const (X := Δ[0]) t) := by
  refine IsPullback.paste_vert ?_ (IsPullback.of_hasPullback label (SSet.const (X := Δ[0]) t))
  refine IsPullback.of_right (h₁₂ := pullback.snd β κ) (h₂₂ := β) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback β κ).flip
  rw [pullback.lift_snd, Category.comp_id]
  exact (IsPullback.of_hasPullback (pullback.fst label (SSet.const (X := Δ[0]) t) ≫ β) κ).flip

variable {labelBand : ConfBand ⟶ Band} {bConf : ConfBand ⟶ Conf}

/-- A configuration over a point of the band is one at its label. -/
abbrev bandFibre (hConf : labelBand ≫ j = bConf ≫ label) (a : Band _⦋0⦌) :
    pullback labelBand (SSet.const (X := Δ[0]) a) ⟶
      pullback label (SSet.const (X := Δ[0]) (j.app (op ⦋0⦌) a)) :=
  pullback.lift (pullback.fst _ _ ≫ bConf) (pullback.snd _ _) (by
    rw [Category.assoc, ← hConf, pullback.condition_assoc, SSet.const_comp])

/-- **Values of universal caps are a trivial fibration over a band** when over one point in each
of its components the value is a weak equivalence on the configurations there with chosen caps. -/
theorem rlp_capValues_of_fibre [SSet.KanComplex Band] {εBand : VBand ⟶ Band} [Fibration εBand]
    (hConf : labelBand ≫ j = bConf ≫ label) {capLabel : CapBand ⟶ Band} [Fibration capLabel]
    {bCap : CapBand ⟶ universalFamily β κ P}
    (sqCap : IsPullback capLabel bCap j (familyLabel label β κ P))
    {capConf : CapBand ⟶ ConfBand} (hcap : capConf ≫ labelBand = capLabel)
    (hcap' : capConf ≫ bConf =
      bCap ≫ (componentsSubcomplex (capped β κ) P).ι ≫ pullback.fst _ _)
    {toBand : ConfBand ⟶ VBand} (hband : toBand ≫ εBand = labelBand)
    [Fibration (capConf ≫ toBand)]
    (h : ∀ s : Band _⦋0⦌, ∃ a : Band _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk s ∧
      ∃ v : pullback label (SSet.const (X := Δ[0]) (j.app (op ⦋0⦌) a)) ⟶
          pullback εBand (SSet.const (X := Δ[0]) a),
        bandFibre hConf a ≫ v = pullback.map _ _ εBand (SSet.const (X := Δ[0]) a) toBand (𝟙 _)
            (𝟙 _) (by simp [hband]) (by simp) ∧
        Canon.IsWeakEquivalence ((componentsSubcomplex _
          (SSet.mapπ₀ (cappedAt label β κ (j.app (op ⦋0⦌) a)) ⁻¹' P)).ι ≫
            pullback.fst _ κ ≫ v)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (capConf ≫ toBand) := by
  refine rlp_of_fibre_in_components (π := capLabel) (ε := εBand)
    (by rw [Category.assoc, hband, hcap]) fun s ↦ ?_
  obtain ⟨a, ha, v, hv, hw⟩ := h s
  refine ⟨a, ha, ?_⟩
  let t := j.app (op ⦋0⦌) a
  have sq := (DimensionOne.isPullback_components_preimage (cappedAt label β κ t) P).paste_vert
    (isPullback_cappedAt t)
  have sq' : IsPullback (pullback.fst capLabel (SSet.const (X := Δ[0]) a) ≫ bCap)
      (pullback.snd _ _) (familyLabel label β κ P) (SSet.const (X := Δ[0]) t) := by
    have := (IsPullback.of_hasPullback capLabel (SSet.const (X := Δ[0]) a)).paste_horiz sqCap.flip
    rwa [SSet.const_comp] at this
  let φ := sq'.isoIsPullback _ _ sq
  have hφ : φ.hom ≫ (componentsSubcomplex _ (SSet.mapπ₀ (cappedAt label β κ t) ⁻¹' P)).ι ≫
      pullback.fst _ κ = pullback.map capLabel _ labelBand (SSet.const (X := Δ[0]) a) capConf
        (𝟙 _) (𝟙 _) (by simp [hcap]) (by simp) ≫ bandFibre hConf a := by
    refine pullback.hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine Eq.trans ?_ (((congrArg (pullback.fst capLabel (SSet.const (X := Δ[0]) a) ≫ ·)
      hcap'.symm).trans (by
        simp only [bandFibre, pullback.map, Category.assoc]
        rw [pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc])))
    rw [← Category.assoc (pullback.fst capLabel _), ← sq'.isoIsPullback_hom_fst _ _ sq]
    refine Eq.trans ?_ (Category.assoc φ.hom _ _).symm
    simp only [Category.assoc]
    exact congrArg (φ.hom ≫ ·) ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst β κ)
        (Canon.componentsLift_ι P _ _).symm).trans (Category.assoc _ _ _))))
  have e : φ.hom ≫ (componentsSubcomplex _ (SSet.mapπ₀ (cappedAt label β κ t) ⁻¹' P)).ι ≫
      pullback.fst _ κ ≫ v = pullback.map capLabel (SSet.const (X := Δ[0]) a) εBand
        (SSet.const (X := Δ[0]) a) (capConf ≫ toBand) (𝟙 _) (𝟙 _)
        (by simp [hband, hcap]) (by simp) := by
    rw [reassoc_of% hφ, hv, pullback.map_comp]
    simp
  rw [← e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp hw

variable {N' N S C V : SSet.{0}} [SSet.KanComplex N'] [SSet.KanComplex N]

/-- **Chosen configurations with caps from pairs with chosen caps.**  Through an equivalence of
configurations and one of their pairs with caps, which keep the chosen components, the value is a
weak equivalence on the one as soon as it is on the other. -/
theorem isWeakEquivalence_components_of_capPairs {β' : N' ⟶ B} [Fibration κ] {g : N ⟶ S}
    {π : C ⟶ S} [Fibration π] {a : N' ⟶ N} (ha : Canon.IsWeakEquivalence a)
    {φ : pullback β' κ ⟶ pullback (a ≫ g) π} (hφ : Canon.IsWeakEquivalence φ)
    (hfst : φ ≫ pullback.fst _ _ = pullback.fst _ _) {U : Set (SSet.π₀ C)}
    {S' : Set (SSet.π₀ (pullback β' κ : SSet.{0}))}
    (hS : ∀ c, c ∈ S' ↔ SSet.mapπ₀ (φ ≫ pullback.snd _ _) c ∈ U) {ev : N ⟶ V}
    (h : Canon.IsWeakEquivalence ((capPairs g π U).ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex _ S').ι ≫ pullback.fst _ _ ≫ a ≫ ev) := by
  have := Canon.fibration_pullback_fst β' κ
  have := Canon.fibration_pullback_fst (a ≫ g) π
  have : SSet.KanComplex (pullback β' κ : SSet.{0}) := isFibrant_of_fibration (pullback.fst β' κ)
  have : SSet.KanComplex (pullback (a ≫ g) π : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst (a ≫ g) π)
  let U' := SSet.mapπ₀ (pullback.snd (a ≫ g) π) ⁻¹' U
  have hiff : ∀ c, c ∈ S' ↔ SSet.mapπ₀ φ c ∈ U' := fun c ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    rw [hS, Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply]
  let k := componentsLift U' ((componentsSubcomplex _ S').ι ≫ φ) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk φ]
    exact (hiff _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have hk := Canon.isWeakEquivalence_componentsLift hφ hiff (Canon.componentsLift_ι _ _ _ :
    k ≫ _ = _)
  have e : k ≫ (capPairs (a ≫ g) π U).ι ≫ pullback.fst _ _ ≫ a ≫ ev =
      (componentsSubcomplex _ S').ι ≫ pullback.fst _ _ ≫ a ≫ ev := by
    rw [Canon.componentsLift_ι_assoc, Category.assoc, reassoc_of% hfst]
  rw [← e]
  exact hk.comp (CobordismLow.Local.isWeakEquivalence_components_pullback_of_map ha g π U h)

end TangleGeneral.Values

end
