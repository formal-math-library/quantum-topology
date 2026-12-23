import Canon.Lemmas.HigherCat.SegalComposition
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedValues
import Canon.TangleGeneral.DimensionOne.Proofs.Origin
import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedPaths
import Canon.TangleGeneral.Pointed.Proofs.Fibrewise

/-!
# Aligned configurations from those over objects

Maps out of the intervals are, up to homotopy, constant at an object.  So each configuration with a
cap has in its component, over the same turn, one over an object, and forcing data at the based
squares of aligned turns make one fibre of the pairs of fillers contractible in every chosen
component.

## Main results

* `TangleGeneral.DimensionOne.exists_atTurn_component`: **each configuration with a cap is, up
  to its component, one over an object at its turn.**
* `TangleGeneral.DimensionOne.exists_isWeakEquivalence_pairFillers_fibre_of_basedData`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift toUnit)
open HigherBord (ExtSimplex)
open TangleGeneral.Generation (Turn forgetSign cellIndex_eq_cubeIndex exists_isAligned_vertex
  IsAligned)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

section Component

variable {k : ℕ} {C : NUpleSimplicialSpace.{0} (k + (0 + 1))}

/-- **Each configuration with a cap is, up to its component, one over an object at its turn.** -/
theorem exists_atTurn_component (hS : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (q : (cappedConfigurations k (Canon.InjectiveReplacement.obj C)) _⦋0⦌) :
    ∃ (x : C.Obj) (w : _), SSet.π₀.mk
      ((atTurn (representableBoundaryι _)
          (extremumEnds k (Canon.InjectiveReplacement.obj C) true) x
          ((cappedTurn k (Canon.InjectiveReplacement.obj C)).app _ q) ≫
        cappedConfigurationsι (representableBoundaryι _)
          (extremumEnds k (Canon.InjectiveReplacement.obj C) true) x).app (op ⦋0⦌) w) =
      SSet.π₀.mk q := by
  let Z := Canon.InjectiveReplacement.obj C
  let ε := timedEmpty (basePlanes k Bool)
  have hT := Local.isTarget_replacement hS hK
  have := Canon.mapSpace.kanComplex (X := HigherBord.IntN (k + (0 + 1))) hT.fibrant
  have := kanComplex_tensor (turns k) (mapSpace (HigherBord.IntN (k + (0 + 1))) Z)
  have := Glued.fibration_of_rlp (rlp_singMap_configBase (k := k) hT)
  have := Canon.mapSpace.fibration_precomp ε hT.fibrant
  have : Fibration (configRestrict ε (Canon.InjectiveReplacement.obj C)) :=
    (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _
      (mem_fibrations (Local.singMap (Local.graph (configBase k)) _))
      (mem_fibrations (mapSpace.precomp ε _)))
  have := fibration_whiskerLeft (turns k) (configRestrict ε Z)
  have := Canon.mapSpace.fibration_precomp
    (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) (k + (0 + 1)))) hT.fibrant
  have := Canon.fibration_pullback_fst (extremumEnds k Z true) (cellCaps k Z)
  let t := (cappedTurn k Z).app _ q
  let r := pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫ turns k ◁ configRestrict ε Z
  let z := (pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫ snd _ _ ≫
    configRestrict ε Z).app _ q
  obtain ⟨x, hx⟩ := Pointed.exists_constAt_component hK
    (fun d ↦ HigherBord.IntN.isWeakEquivalence_toUnit _ d)
    ((HigherCat.Bridge.coherentNatIso _ C).inv.app _ z)
  have hx' := congrArg (SSet.mapπ₀ (HigherCat.Bridge.coherentNatIso
    (HigherBord.IntN (k + (0 + 1))) C).hom) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Iso.inv_hom_id,
    NatTrans.id_app, ConcreteCategory.id_apply] at hx'
  let l : mapSpace (HigherBord.IntN (k + (0 + 1))) Z ⟶ turns k ⊗ _ :=
    lift (SSet.const t) (𝟙 _)
  have hv : SSet.mapπ₀ r (SSet.π₀.mk q) = SSet.π₀.mk
      (l.app _ ((Pointed.constPoint _ C x).app _ (SSet.yonedaEquiv (𝟙 Δ[0])))) := by
    rw [SSet.mapπ₀_mk, ← SSet.mapπ₀_mk l, show SSet.π₀.mk ((Pointed.constPoint _ C x).app _
      (SSet.yonedaEquiv (𝟙 Δ[0]))) = SSet.π₀.mk z from ?_, SSet.mapπ₀_mk]
    · have e : r = lift (cappedTurn k Z) (pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫
          snd _ _ ≫ configRestrict ε Z) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [r]) (by simp [r])
      rw [e]
      refine congrArg SSet.π₀.mk (Prod.ext ?_ ?_)
      · exact (HigherCat.const_app_vertex (K := mapSpace (HigherBord.IntN (k + (0 + 1))) Z)
          t z).symm
      · rfl
    · rw [Pointed.constPoint, HigherCat.const_app_vertex]
      exact hx'
  obtain ⟨q', hq', hr⟩ := exists_mk_eq_and_app_eq r (SSet.π₀.mk q) hv
  let Q : Δ[0] ⟶ cappedConfigurations k Z := SSet.const q'
  have hQ : Q ≫ r = lift (SSet.const t) (Pointed.constPoint _ C x) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hr]
    rfl
  let y : Δ[0] ⟶ pointedConfigurations ε x :=
    pullback.lift (Q ≫ pullback.fst _ _ ≫ snd _ _) (𝟙 _) (by
      have := congrArg (· ≫ snd _ _) hQ
      simpa [r] using this)
  have hy : Q ≫ pullback.fst _ _ =
      y ≫ lift (SSet.const t) (𝟙 _) ≫ turns k ◁ pullback.fst _ _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h := congrArg (· ≫ fst _ _) hQ
      simp only [r, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] at h ⊢
      rw [h]
      erw [CartesianMonoidalCategory.lift_fst]
    · simp only [y, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, pullback.lift_fst]
  refine ⟨x, SSet.yonedaEquiv (pullback.lift y (Q ≫ pullback.snd _ _) ?_), ?_⟩
  · simp only [Category.assoc]
    rw [← reassoc_of% hy, pullback.condition]
  · rw [← SSet.yonedaEquiv_comp, ← hq']
    refine congrArg SSet.π₀.mk (Eq.trans (congrArg SSet.yonedaEquiv ?_)
      (SSet.yonedaEquiv_const q'))
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hy.symm
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
      rfl

end Component

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))}
  (hC : IsTangleTarget (j + 1) (C : Local.Diagram (j + 2)))
  (φ : pullback (signedEnds (j + 1) (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp (cellEdgeι (j + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (birthBoundary (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C))

include hC in
/-- **Forcing data at the based squares of aligned turns give the hypothesis on aligned
configurations**: in each chosen component some fibre of the pairs of fillers is contractible. -/
theorem exists_isWeakEquivalence_pairFillers_fibre_of_basedData
    (hdata : ∀ (x : C.Obj) (a : (turns (j + 1)) _⦋0⦌)
      (ha : IsAligned ((show C(ExtSimplex 0, Turn 0 (j + 1)) from a.1) (ExtSimplex.vertex 0))) w,
      Nonempty (ForcingData (cellIndex_eq_cubeIndex j) φ
        ((signLift (cappedTurn (j + 1) _) (startSign a)).app (op ⦋0⦌)
          ((turnCapped x (alignedBoundary x (startSign a)) a
            (alignedBoundary_square x a ha)).app _ w))
        ((signLift (cappedTurn (j + 1) _) !(startSign a)).app (op ⦋0⦌)
          ((turnCapped x (alignedBoundary x (startSign a)) a
            (alignedBoundary_square x a ha)).app _ w))))
    (c : (pullback (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌)
    (hc : SSet.mapπ₀ (pullback.snd _ _) (SSet.π₀.mk c) ∈
      classesBelow (pullback.snd _ _)
        (Set.range (SSet.mapπ₀ (pairFillers φ (birthBoundary (j + 1)).ι)))) :
    ∃ a : (pullback (forgetSign 0 (j + 1))
        (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk c = SSet.π₀.mk a ∧ HigherCat.IsWeakEquivalence
        (toUnit (pullback (pairFillers φ (birthBoundary (j + 1)).ι)
          (SSet.const (X := Δ[0]) a))) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d ↦ hC.kanComplex d.unop
  have hf := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  have hR := hC.replacement
  have := fibration_cappedTurn (k := j + 1) (Local.isTarget_replacement hC.isNFoldSegal.1 hK)
  have := Canon.fibration_pullback_fst (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C))
  obtain ⟨s, hs, hs'⟩ := exists_isAligned_vertex
    ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) _)).app _ c)
  obtain ⟨a, hca, hat⟩ := exists_mk_eq_and_app_eq (pullback.fst (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C))) (SSet.π₀.mk c)
    ((SSet.mapπ₀_mk _ c).trans hs)
  let q := (pullback.snd (forgetSign 0 (j + 1)) (cappedTurn (j + 1) _)).app _ a
  let t := (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)).app _ q
  have ht : t = (forgetSign 0 (j + 1)).app _ s := by
    rw [← hat, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
  have ha : IsAligned ((show C(ExtSimplex 0, Turn 0 (j + 1)) from t.1) (ExtSimplex.vertex 0)) := by
    rw [ht]
    exact hs'
  obtain ⟨b, hb⟩ := exists_signLift_app_eq (cappedTurn (j + 1) _) a
  obtain ⟨x, w', hw⟩ := exists_atTurn_component hC.isNFoldSegal.1 hK q
  have := isIso_squareFillers x (alignedBoundary x (startSign t)) (alignedBoundary_square x t ha)
  let w := (inv (squareFillers x (alignedBoundary x (startSign t))
    (alignedBoundary_square x t ha))).app _ w'
  let q' := (turnCapped x (alignedBoundary x (startSign t)) t
    (alignedBoundary_square x t ha)).app (op ⦋0⦌) w
  have hq' : SSet.π₀.mk q' = SSet.π₀.mk q := by
    refine Eq.trans (congrArg SSet.π₀.mk ?_) hw
    simp only [q', w]
    rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id_assoc]
  refine ⟨(signLift (cappedTurn (j + 1) _) b).app _ q', ?_, ?_⟩
  · rw [← SSet.mapπ₀_mk (signLift (cappedTurn (j + 1) _) b), hq', SSet.mapπ₀_mk, hb, hca]
  · rw [← hca, SSet.mapπ₀_mk, ← hq'] at hc
    have hp := fun b ↦ exists_pairFillers_signLift φ hf hc b
    obtain ⟨D⟩ := hdata x t ha w
    have h := D.isWeakEquivalence_toUnit_pairFillers hf hR.isNFoldSegal
      (hR.satisfiesCSS _ le_rfl) (Values.plane_replacement hC le_rfl).2 (hp _) (hp _)
    rcases Bool.eq_or_eq_not b (startSign t) with rfl | rfl
    exacts [h.1, h.2]

end TangleGeneral.DimensionOne
