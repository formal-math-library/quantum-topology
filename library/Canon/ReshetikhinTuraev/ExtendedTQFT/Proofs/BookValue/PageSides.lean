/-
The maps to the circle on the double of a page which extend to the two sides of an open book.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleSides
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Word
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.PageClasses
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.PageComparison

/-!
# The two sides of an open book

The closed 2-cell of an open book opens by a fold of the page, and its rest is the monodromy on the
page followed by a cofold.  So, for data of the circle forwarded to an input, the directions from
the slots give maps on the double of the page which extend over the first part, and their changes by
the monodromy extend over the rest.

## Main definitions

* `FurtherProofs.BookValue.pageDouble D n`: the 1-cell of the double of the page.

## Main results

* `FurtherProofs.BookValue.exists_isCofoldMap_pageCounit`: the end of the closed 2-cell.
* `FurtherProofs.BookValue.exists_page_sides`: the maps.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig Set Function AlgebraicTopology
open BordismPresentation BordismPresentation.Signature FurtherProofs.PlanarBook
open BordismPresentation.Model BordismPresentation.SignatureLayer
open TwoBordism (Class)
open Oriented Oriented.CobBicat
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev ReshetikhinTuraev.BookValue
open Manifold (halfLineMk IsFundamentalCycle)
open BordismPresentation.Fold (IsCofoldMap)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.BookValue

/-- **The third step of the closed 2-cell is a cofold**, and the first step is its reversal. -/
theorem exists_isCofoldMap_pageCounit {I : BuildInput} (hI : I.IsCircleInput) (n : ℕ) :
    ∃ (r : BordismB.carrier (glue I.data.unit (coproduct I.data (n + 1))) ≃ₜ
        BordismB.carrier (glue (product I.data (n + 1)) I.data.counit))
      (V : TwoBordism (glue (glue I.data.unit (coproduct I.data (n + 1)))
        (glue (product I.data (n + 1)) I.data.counit)) (BordismB.cylinder (.empty 1)))
      (q : _ → V.carrier),
      (∀ y, r (BordismB.outCollar (glue I.data.unit (coproduct I.data (n + 1))) (halfLineMk 0, y)) =
        BordismB.inCollar (glue (product I.data (n + 1)) I.data.counit) (halfLineMk 0, y)) ∧
      Class.mk V = pageCounit I.data (n + 1) ∧
      classTimeReverse (Class.mk V) = pageUnit I.data (n + 1) ∧ IsCofoldMap r.symm V q := by
  obtain ⟨r, hi, ho, W, q, hW, hq⟩ := isFold_pageUnit hI n
  have hrev := rev_pageCounit (I.isReversedData hI.rev_assoc hI.rev_twist)
    (cellReverse_cellReverse I.nu) (n + 1)
  refine ⟨r, _, _, ho, ?_, ?_, hq.timeReverse r hi ho⟩
  · exact (classTimeReverse_mk W).symm.trans ((congrArg classTimeReverse (hW.trans hrev.symm)).trans
      (cellReverse_cellReverse (pageCounit I.data (n + 1))))
  · exact (congrArg classTimeReverse (classTimeReverse_mk W).symm).trans
      ((classTimeReverse_classTimeReverse _).trans hW)

/-- The rest of the closed 2-cell of the input, for a monodromy which is a mapping cylinder. -/
theorem pageTail_ofDiffeo {I : BuildInput} {n : ℕ} {b : Monodromy n}
    {L : CollarDiffeo (N := circle) (product I.data (n + 2)) (product I.data (n + 2))}
    (hL : (lift I.data (b.cell I.data)).hom = Class.ofDiffeo L) :
    pageTail I.data b = Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl
      (glue I.data.unit (coproduct I.data (n + 2)))) (glueDiffeo L
        (CollarDiffeo.refl I.data.counit))) ≫ pageCounit I.data (n + 2) := by
  refine congrArg (· ≫ pageCounit I.data (n + 2)) (Eq.trans ?_ (mapCyl_whiskerLeft
    (I.data.unit ≫ coproduct I.data (n + 2)) (glueDiffeo L (CollarDiffeo.refl I.data.counit))))
  exact congrArg ((I.data.unit ≫ coproduct I.data (n + 2)) ◁ ·)
    ((congrArg (· ▷ I.data.counit) hL).trans (mapCyl_whiskerRight L I.data.counit))

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

variable (D) in
/-- The 1-cell of the double of the page with `n` holes. -/
abbrev pageDouble (n : ℕ) : Hom (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit)
    (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit) :=
  B.hom ((D.unit ≫ coproduct D n) ≫ product D n ≫ D.counit)

/-- **The two sides of an open book.** -/
theorem exists_page_sides (F : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput)
    (hcmp : AreDiffeoComparisons D I hx em ec eu ee) {n : ℕ} (b : Monodromy n)
    {χ : BordismB.carrier (glue (product I.data (n + 2)) I.data.counit) → ℂ} (hχ : Continuous χ)
    (hinj : Injective χ) (hpage : ∀ p, χ p ∈ page (n + 1))
    (hend : ∀ y, χ (BordismB.inCollar (glue (product I.data (n + 2)) I.data.counit)
      (halfLineMk 0, y)) ∉ pageInterior (n + 1))
    (hsm : ∀ k : Fin (n + 1), ∃ p₀, ‖χ p₀ - k.val‖ ∈ Ioo (1 / 20) (1 / 2) ∧
      MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) χ p₀ ∧
      (BordismB.orientation (glue (product I.data (n + 2)) I.data.counit)).PreservesAt
        PlanarDomain.planeOrientation χ p₀)
    {L : CollarDiffeo (N := circle) (product I.data (n + 2)) (product I.data (n + 2))}
    (hL : (lift I.data (b.cell I.data)).hom = Class.ofDiffeo L)
    (hχL : ∀ p, χ (glueDiffeo L (CollarDiffeo.refl I.data.counit) p) =
      monodromy b.word (holeTurn b.framing 1 (χ p))) :
    ∃ q q' a : Fin (n + 1) → C((pageDouble D (n + 2)).closed.carrier, UnitAddCircle),
      (∀ k, circleClass (q' k) = circleClass (q k) +
        ∑ j, ((strandMatrix b.word b.framing).map (Int.cast : ℤ → ℝ)) k j • circleClass (a j)) ∧
      (∀ j, circleClass (a j) ∈ LinearMap.range
        (singularCohomologyB.map ℝ ℝ 1 (boundaryMap (pageDouble D (n + 2))))) ∧
      (∀ {σ : singularChain (pageDouble D (n + 2)).closed.carrier 2},
        IsFundamentalCycle (pageDouble D (n + 2)).closed.orientation σ →
        singularChainBoundary (pageDouble D (n + 2)).closed.carrier 2 σ = 0 →
        ∀ {C : LinearMap.BilinForm ℝ
            (singularCohomologyB ℝ (pageDouble D (n + 2)).closed.carrier ℝ 1)},
          (∀ φ ψ : singularCocyclesB ℝ (pageDouble D (n + 2)).closed.carrier ℝ 1,
            C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
              Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
          ∀ j k, C (circleClass (a j)) (circleClass (q k)) = if j = k then 1 else 0) ∧
      (∀ X : TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)) (pageDouble D (n + 2)),
        TwoClass.mk X = B.hom₂ (pageUnit D (n + 2)) → ∀ j,
        ∃ H : C(↥(closure (range X.inclTarget)ᶜ), UnitAddCircle), ∀ p hp,
          H ⟨X.inclTarget ((pageDouble D (n + 2)).boundaryIncl p), hp⟩ = q j p) ∧
      ∀ X : TwoHom (pageDouble D (n + 2)) (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)),
        TwoClass.mk X = B.hom₂ (pageTail D b) → ∀ j,
        ∃ H : C(↥(closure (range X.inclSource)ᶜ), UnitAddCircle), ∀ p hp,
          H ⟨X.inclSource ((pageDouble D (n + 2)).boundaryIncl p), hp⟩ = q' j p := by
  have hA := isEmpty_bounding_unit B
  obtain ⟨r, V, qV, hr, hV, hV', hq⟩ := exists_isCofoldMap_pageCounit hI (n + 1)
  obtain ⟨φP, hφP⟩ := exists_pageCmp hcmp (n + 2)
  obtain ⟨φR, hφR⟩ := exists_coPageCmp hcmp (n + 2)
  obtain ⟨eP, hPo, hP, hPi, -⟩ := MonoidalCells.exists_bord_diffeo
    (f' := glue (product I.data (n + 2)) I.data.counit) φP
  obtain ⟨eR, -, hR, -, hRo⟩ := MonoidalCells.exists_bord_diffeo
    (f' := glue I.data.unit (coproduct I.data (n + 2))) φR
  let M := glueDiffeo L (CollarDiffeo.refl I.data.counit)
  let rP : C((B.hom (D.unit ≫ coproduct D (n + 2))).bordism.carrier,
      (B.hom (product D (n + 2) ≫ D.counit)).bordism.carrier) :=
    ⟨fun p => eP.symm (r (eR p)), eP.symm.continuous.comp (r.continuous.comp eR.continuous)⟩
  let LP : C((B.hom (product D (n + 2) ≫ D.counit)).bordism.carrier,
      (B.hom (product D (n + 2) ≫ D.counit)).bordism.carrier) :=
    ⟨fun p => eP.symm (M (eP p)),
      eP.symm.continuous.comp (M.toDiffeomorph.continuous.comp eP.continuous)⟩
  obtain ⟨q, q', a, hq₁, hq₂, hqq, ha, hval⟩ := exists_page_classes
    (B.bicategoryCells.isGluing (D.unit ≫ coproduct D (n + 2)) (product D (n + 2) ≫ D.counit))
    (e := fun p => χ (eP p)) (hχ.comp eP.continuous) (hinj.comp eP.injective)
    (fun p => hpage _) (fun y => by rw [hPi]; exact hend _) (hasSides_power hx _)
    (fun k => by
      obtain ⟨p₀, hp₀, hd, ho⟩ := hsm k
      obtain ⟨p₁, rfl⟩ := eP.surjective p₀
      have hde := eP.mdifferentiable (by simp) p₁
      exact ⟨p₁, hp₀, hd.comp p₁ hde, ho.comp (hPo p₁) hd hde⟩) rP
    (fun y => eP.toEquiv.symm_apply_eq.2 (by rw [hRo]; exact (hr _).trans (hPi y).symm))
    b.strandPerm_word b.framing LP
    (fun p => (congrArg χ (eP.apply_symm_apply _)).trans (hχL _))
  refine ⟨q, q', a, hqq, ha, hval, fun X hX j => ?_, fun X hX j => ?_⟩
  all_goals
    let u : C(BordismB.carrier (glue (product I.data (n + 2)) I.data.counit), UnitAddCircle) :=
      ⟨fun p => slotAngle (χ p - j.val),
        continuous_slotAngle_sub hχ fun p => ne_slot_of_mem_page (hpage p) j⟩
    obtain ⟨w, wL, wR, wT, wI, wO⟩ := exists_map_of_cofold hq u (c := (0 : UnitAddCircle))
      fun y => Empty.elim y
    obtain ⟨Φ, hΦ, Φl, Φr⟩ := B.cells.exists_compCmp_ofDiffeo hφR hφP
    obtain ⟨Φ₁, hΦ₁, -, -⟩ := B.cells.exists_idIso_ofDiffeo B.cells.obj_unit_eq
  · have hS : HasShape (classTimeReverse (Class.mk V)) (shapeOf V).reverse :=
      HasShape.timeReverse ⟨V, rfl, isShapeOf_shapeOf V⟩
    have hF := forwards_pageUnit F (n + 2)
    rw [← hV'] at hF
    obtain ⟨v, vS, vT, vI, vO⟩ := MonoidalCells.exists_map_of_forwards hΦ₁ hΦ hF hS w
      (c := (0 : UnitAddCircle)) (fun z => wI _) (fun z => wO _) (W := X.bordism)
      (congrArg TwoClass.bordismClass hX)
    refine X.exists_map_off_target v 0 (fun p => (vS p).trans (wT _)) vI vO (q j)
      (fun p => hA.elim p) (fun p => hA.elim p) fun p => ?_
    rcases (B.cells.isGluing (D.unit ≫ coproduct D (n + 2))
      (product D (n + 2) ≫ D.counit)).exists_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine ((hq₁ j).1 p).trans (Eq.symm ((vT _).trans ?_))
      refine (congrArg (fun t => w ((shapeOf V).src t)) ((Φl p).trans
        (congrArg (glueL _ _) ((hR p).symm.trans (r.symm_apply_apply _).symm)))).trans
          ((wL _).trans (congrArg u (eP.apply_symm_apply _).symm))
    · refine ((hq₁ j).2 p).trans (Eq.symm ((vT _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf V).src t)) (Φr p)).trans
        ((wR _).trans (congrArg u (hP p).symm))
  · let G := glueDiffeo (CollarDiffeo.refl (glue I.data.unit (coproduct I.data (n + 2)))) M
    have hS : HasShape (Class.vcomp (Class.ofDiffeo G) (Class.mk V)) ((shapeOf V).relabelSrc G) :=
      HasShape.ofDiffeo_vcomp ⟨V, rfl, isShapeOf_shapeOf V⟩ _
    have hF := (forwards_pageTail F b).trans (congrArg (fun t => CategoryStruct.comp _ t)
      ((pageTail_ofDiffeo hL).trans (congrArg (fun t => CategoryStruct.comp _ t) hV.symm)))
    obtain ⟨v, vS, vT, vI, vO⟩ := MonoidalCells.exists_map_of_forwards hΦ hΦ₁ hF hS w
      (c := (0 : UnitAddCircle)) wI wO (W := X.bordism) (congrArg TwoClass.bordismClass hX)
    refine X.exists_map_off_source v 0 (fun p => (vT p).trans (wT _)) vI vO (q' j)
      (fun p => hA.elim p) (fun p => hA.elim p) fun p => ?_
    rcases (B.cells.isGluing (D.unit ≫ coproduct D (n + 2))
      (product D (n + 2) ≫ D.counit)).exists_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine ((hq₂ j).1 p).trans (Eq.symm ((vS _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf V).src t)) ((congrArg G (Φl p)).trans
        ((glueDiffeo_glueL _ _ _).trans (congrArg (glueL _ _)
          ((hR p).symm.trans (r.symm_apply_apply _).symm))))).trans
            ((wL _).trans (congrArg u (eP.apply_symm_apply _).symm))
    · refine ((hq₂ j).2 p).trans (Eq.symm ((vS _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf V).src t)) ((congrArg G (Φr p)).trans
        (glueDiffeo_glueR _ _ _))).trans ((wR _).trans
          (congrArg u ((congrArg M (hP p).symm).trans (eP.apply_symm_apply _).symm)))

end FurtherProofs.BookValue
