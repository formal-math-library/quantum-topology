import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixKnot
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.LinkValue

/-!
# The numbers of the empty link and of the unknot

A link without components gets `D⁻¹` from the formula, and the unknot framed `0` gets `1`.

## Main results

* `Canon.Modular.linkValue_of_numComponents_eq_zero`
* `Canon.Modular.linkValue_flatUnknot`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Modular

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsFusionCategory k C]

open SlicedTangle

/-- A link without components gets `D⁻¹`. -/
theorem linkValue_of_numComponents_eq_zero (D : k) {L : SpatialFramedLink}
    (hL : L.numComponents = 0) : linkValue k C D L = D⁻¹ := by
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  rw [linkValue_eq D hd.isComponentLabelled hd.representsFramed]
  have : IsEmpty (Fin L.numComponents) := by rw [hL]; infer_instance
  have hs : d.slices = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => by
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact nomatch box
    | crossing a => exact isEmptyElim a.1
    | cup a => exact isEmptyElim a.1
    | cap a => exact isEmptyElim a.1
  obtain ⟨w, hw⟩ := d
  obtain rfl : w = [] := hs
  have hp : L.sigmaPos = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans_eq (by simp [hL]))
  have hn : L.sigmaNeg = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans_eq (by simp [hL]))
  rw [reshetikhinTuraevFormula, colouringSum, Fintype.sum_unique, hp, hn]
  erw [endScalar_id (k := k) (X := 𝟙_ C)]
  simp [hL]

/-- The unknot framed `0` gets `1`. -/
theorem linkValue_flatUnknot (D : k) (hD : D ^ 2 = sphericalDim k C) (hD0 : D ≠ 0) :
    linkValue k C D CircleFraming.flatUnknot = 1 := by
  have hd : (circleDiagram (0 : Fin 1)).IsComponentLabelled := by
    unfold IsComponentLabelled; decide +kernel
  have hrep : (circleDiagram (0 : Fin 1)).linkDiagram.RepresentsFramed CircleFraming.flatUnknot :=
    BottomTangleExamples.circles_one_representsFramed.of_isIso ⟨by decide +kernel,
      finCongr (by decide +kernel), by decide +kernel, by decide +kernel⟩
  have hs : CircleFraming.flatUnknot.sigmaPos = 0 ∧ CircleFraming.flatUnknot.sigmaNeg = 0 := by
    unfold SpatialFramedLink.sigmaPos SpatialFramedLink.sigmaNeg
    rw [CircleFraming.flatUnknot.realForm_linkingMatrix_of_numComponents_eq_one rfl
        CircleFraming.framingNumber_flatUnknot, QuadraticForm.sigPos_weightedSumSquares,
      QuadraticForm.sigNeg_weightedSumSquares]
    simp [CircleFraming.flatUnknot, Link.unlink]
  have hsum : colouringSum k C (circleDiagram (0 : Fin 1)) hd = sphericalDim k C := by
    simp only [colouringSum, Fin.prod_univ_one, eval_circleDiagram]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (SimpleClass C)) _
      (fun s => qdim k s.rep * qdim k s.rep) fun _ => rfl).trans ?_
    rw [sphericalDim]
    exact Finset.sum_congr (by ext; simp) fun s _ => (sq _).symm
  rw [linkValue_eq D hd hrep, reshetikhinTuraevFormula, hsum, hs.1, hs.2, ← hD]
  simp [hD0]

end Canon.Modular

end
