import Canon.TangleGeneral.Assembly.Proofs.RegularFibre
import Canon.TangleGeneral.Descent.Proofs.Comparison
import Canon.TangleGeneral.Descent.Proofs.ConstantSimplices
import Canon.TangleGeneral.Descent.Proofs.Fibration
import Canon.TangleGeneral.Labels.Proofs.Contractible
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# Values of sections at a label

The theories on labelled tangles have sections over the singular simplices of the space of labels.
The fibre of the values over a label is the space of endomorphisms of the base object, and the value
of the section of a theory there is the value of the theory at the labelled point.

## Main definitions

* `TangleGeneral.Descent.theoriesToFibre c π y`: the theories over a label, in the fibre there.

## Main results

* `TangleGeneral.Descent.exists_isWeakEquivalence_fibre`: the fibre of the values.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels TangleGeneral.Local

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Y : Type} [TopologicalSpace Y]

section Fibre

variable {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) (π : C(Y, Planes r e n)) (y : Y)

/-- The plane of a constant label is constant. -/
theorem apply_const (p : PUnit) :
    π (ContinuousMap.const PUnit y p) = ContinuousMap.const PUnit (π y) p :=
  rfl

/-- The theories over a label, in the fibre of the values there. -/
def theoriesToFibre : theories c (ContinuousMap.const PUnit (π y)) ⟶
    pullback (pullback.snd (proj r c) (singPlanes π))
      (SSet.const (X := Δ[0]) (TopCat.toSSetObj₀Equiv.symm y)) :=
  reading _ _ ≫ Glued.sectionEval _ pointVertex ≫
    Glued.fibreMap (isPullback_valueMap c _ (apply_const π y)) pointVertex

/-- The theories over a label are the fibre of the values there. -/
theorem isWeakEquivalence_theoriesToFibre
    (h : Canon.IsWeakEquivalence (reading c (ContinuousMap.const PUnit (π y)))) :
    Canon.IsWeakEquivalence (theoriesToFibre c π y) := by
  have := Glued.isIso_fibreMap (isPullback_valueMap c _ (apply_const π y)) pointVertex
  have := Glued.isIso_sectionEval isTerminalSingularPoint (pullback.snd (proj r c)
    (singPlanes (ContinuousMap.const PUnit (π y)))) pointVertex
  exact h.comp (.of_isIso (Glued.sectionEval _ _ ≫
    Glued.fibreMap (isPullback_valueMap c _ (apply_const π y)) pointVertex))

/-- The value at a label of the section of a theory is that of its restriction to the label. -/
theorem reading_sectionEval :
    reading c π ≫ Glued.sectionEval _ (TopCat.toSSetObj₀Equiv.symm y) =
      restrictTheories c _ (apply_const π y) ≫ theoriesToFibre c π y := by
  rw [theoriesToFibre, reading_restrictSections_assoc]
  exact congrArg (reading c π ≫ ·)
    (Glued.sectionSpaceRestrict_eval (isPullback_valueMap c _ (apply_const π y)) pointVertex).symm

/-- For a target the fibre of the values over a label is a Kan complex. -/
theorem kanComplex_fibre (hZ : IsTarget Z) :
    SSet.KanComplex (pullback (pullback.snd (proj r c) (singPlanes π))
      (SSet.const (X := Δ[0]) (TopCat.toSSetObj₀Equiv.symm y))) := by
  have := fibration_proj r c hZ
  have := Canon.fibration_pullback_snd (proj r c) (singPlanes π)
  have := Canon.fibration_pullback_snd (pullback.snd (proj r c) (singPlanes π))
    (SSet.const (X := Δ[0]) (TopCat.toSSetObj₀Equiv.symm y))
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  exact isFibrant_of_fibration (pullback.snd _ _)

end Fibre

variable {C : NUpleSimplicialSpace.{0} (e + n)} {x : C.Obj} {π : C(Y, Planes 0 e n)}
  (hC : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C)
  (h₀ : HigherCat.IsWeakEquivalence (evOrigin e n C x)) (z : PathSpace π)
  (hz : pathStart π z = basePoint 0 e n)

/-- The path of a label, over its end. -/
abbrev endLabel : PathSpace (ContinuousMap.const PUnit (π z.1.1)) :=
  ⟨(PUnit.unit, z.1.2), z.2⟩

include hC hS h₀ hz

/-- **The fibre of the values** over a label is the space of endomorphisms of the base object. There
the value of the section of a theory is the value of the theory at the labelled point. -/
theorem exists_isWeakEquivalence_fibre :
    ∃ w : pullback (pullback.snd (proj 0 (baseMap C x)) (singPlanes π))
      (SSet.const (X := Δ[0]) (TopCat.toSSetObj₀Equiv.symm z.1.1)) ⟶ kEnd e C x,
        HigherCat.IsWeakEquivalence w ∧
          HomotopyClass.mk (reading (baseMap C x) π ≫
              Glued.sectionEval (pullback.snd (proj 0 (baseMap C x)) (singPlanes π))
                (TopCat.toSSetObj₀Equiv.symm z.1.1) ≫ w) =
            HomotopyClass.mk (theoriesToPointed C x π ≫ evLabel (pathStart π) z hz C x) := by
  have hZ := isTarget_replacement hS hC
  have := kanComplex_fibre (baseMap C x) π z.1.1 hZ
  have := kanComplex_theories (ContinuousMap.const PUnit (π z.1.1)) (baseMap C x) hZ.fibrant
  obtain ⟨g, hg, hg'⟩ := ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_theoriesToFibre (baseMap C x) π z.1.1
      (isWeakEquivalence_reading_point _ _ hZ))).exists_homotopyInverse
  refine ⟨g ≫ theoriesToPointed C x _ ≫ evLabel (pathStart _) (endLabel z) hz C x,
    (isWeakEquivalence_of_homotopyInverse g _ hg' hg).comp
      ((isWeakEquivalence_theoriesToPointed C x _ hC).comp
        (isWeakEquivalence_evLabel_path hC h₀ (endLabel z) hz)), ?_⟩
  have h := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right
    (restrictTheories (baseMap C x) _ (apply_const π z.1.1)) hg)
    (theoriesToPointed C x _ ≫ evLabel (pathStart _) (endLabel z) hz C x)
  rw [← Category.assoc, reading_sectionEval]
  simp only [Category.assoc, Category.id_comp] at h ⊢
  refine h.trans (congrArg HomotopyClass.mk ?_)
  rw [← Category.assoc, theoriesToPointed_naturality, Category.assoc]
  exact congrArg (theoriesToPointed C x π ≫ ·)
    (restrictLabels_evLabel (a' := pathStart π) _ (fun _ ↦ rfl) (endLabel z) hz)

end TangleGeneral.Descent
