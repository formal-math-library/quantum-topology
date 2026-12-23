/-
Lifts of valid pointings to a space with markings from lifts of their points.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLaws

/-!
# Lifts of valid pointings from their points

When every valid pointing is read from the marking of a marked edge over its arrow between the
marks, it is, after an isomorphism of arrows, alike to the pointing of a 1-morphism.

* `BraidedDualizability.RigidField.IsWitnessMarking.exists_alikePointings_lift`: the lifts.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)} {hW : IsMarked σ}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  (H : IsWitnessMarking hA σ Φ mark)

include H

/-- **Lifts of valid pointings.** If each valid pointing is read from the marking of a marked edge
over its arrow, it is alike to a pointing of a 1-morphism after an isomorphism. -/
theorem IsWitnessMarking.exists_alikePointings_lift
    (hpt : ∀ {a b : MarkedBicat hW}
      (g : (witnessMap hW Φ hΦ).pseudofunctor.obj a ⟶ (witnessMap hW Φ hΦ).pseudofunctor.obj b)
      {τ : markPoint b.mark ⟶ markPoint a.mark ≫ g},
      IsValid P (markedComparison P.complete) R τ →
        ∃ w : levelPoint W 1, markAt σ w 0 = a.mark ∧ markAt σ w 1 = b.mark ∧
          mapPoint Φ w = g.edge ∧ HoPoint.arrow τ =
            HoPoint.arrow ((witnessChainMarking mark w).pointing 0 1 (Fin.zero_le _)))
    {a b : MarkedBicat hW}
    (g : (witnessMap hW Φ hΦ).pseudofunctor.obj a ⟶ (witnessMap hW Φ hΦ).pseudofunctor.obj b)
    {τ : markPoint b.mark ⟶ markPoint a.mark ≫ g}
    (hτ : IsValid P (markedComparison P.complete) R τ) :
    ∃ (g' : a ⟶ b) (j : (witnessMap hW Φ hΦ).pseudofunctor.map g' ≅ g),
      AlikePointings P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) g')
        (τ ≫ markPoint a.mark ◁ j.inv) := by
  obtain ⟨w, h₀, h₁, hw, harr⟩ := hpt g hτ
  let g' : MarkedArr hW a b := ⟨w,
    (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap θ w))
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).trans
        h₀,
    (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap θ w))
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))).trans
        h₁⟩
  obtain rfl : g = (witnessMap hW Φ hΦ).pseudofunctor.map (g' : a ⟶ b) :=
    FFT.markedArr_ext hw.symm
  refine ⟨g', Iso.refl _, ?_⟩
  obtain rfl : τ = H.pointing (hΦ := hΦ) (g' : a ⟶ b) :=
    HoPoint.arrow_injective (harr.trans (H.arrow_pointing (hΦ := hΦ) g').symm)
  refine (congrArg (AlikePointings P (markedComparison P.complete) R _) ?_).mpr hτ.alikePointings
  exact (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)

end BraidedDualizability.RigidField

end
