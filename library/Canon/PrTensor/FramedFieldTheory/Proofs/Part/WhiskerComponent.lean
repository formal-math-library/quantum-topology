/-
Composites with arrows in the components of identities.
-/
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.DegenerateSides
import Canon.TensorCat.TC.Presentation

/-!
# Composites with arrows in the components of identities

Read in the space of all arrows at any level, the composite of two arrows lies in the component
of one of them when the other is in that of an identity, as every invertible arrow is in a
complete space.

* `BraidedDualizability.FFT.π₀_compComposite_eq_compSecond`,
  `BraidedDualizability.FFT.π₀_compComposite_eq_compFirst`: composites at all levels of the
  spaces of arrows.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} (hX : IsNUpleSegal X) {x y z : X.Obj}
  {K : (Fin n → SimplexCategory)ᵒᵖ} (T : ((X.compSpace x y z).obj K) _⦋0⦌)
  {w : ((X.curry _⦋0⦌).obj K) _⦋0⦌}

/-- An arrow under a side of a witness of composition is that side of the triangle under it. -/
theorem homSpaceArrow_compSides :
    ((homSpaceArrow X x y).app K).app (op ⦋0⦌) (((X.compFirst x y z).app K).app (op ⦋0⦌) T) =
        ((X.curry.δ 2).app K).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) T) ∧
    ((homSpaceArrow X y z).app K).app (op ⦋0⦌) (((X.compSecond x y z).app K).app (op ⦋0⦌) T) =
        ((X.curry.δ 0).app K).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) T) ∧
    ((homSpaceArrow X x z).app K).app (op ⦋0⦌) (((X.compComposite x y z).app K).app (op ⦋0⦌) T) =
        ((X.curry.δ 1).app K).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) T) :=
  ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (show X.compFirst x y z ≫ homSpaceArrow X x y =
        hoPullbackFunctor.fst _ _ ≫ X.curry.δ 2 from
          hoPullbackFunctor.map_fst _ _ _ _ _) K) (op ⦋0⦌)) T,
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (show X.compSecond x y z ≫ homSpaceArrow X y z =
        hoPullbackFunctor.fst _ _ ≫ X.curry.δ 0 from
          hoPullbackFunctor.map_fst _ _ _ _ _) K) (op ⦋0⦌)) T,
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (show X.compComposite x y z ≫ homSpaceArrow X x z =
        hoPullbackFunctor.fst _ _ ≫ X.curry.δ 1 from
          hoPullbackFunctor.map_fst _ _ _ _ _) K) (op ⦋0⦌)) T⟩

include hX

/-- **Composing after an arrow in the component of an identity keeps the component.** -/
theorem π₀_compComposite_eq_compSecond
    (h : SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌)
        (((X.compFirst x y z).app K).app (op ⦋0⦌) T)) =
      SSet.π₀.mk (((X.curry.σ 0).app K).app (op ⦋0⦌) w)) :
    SSet.π₀.mk (((homSpaceArrow X x z).app K).app (op ⦋0⦌)
        (((X.compComposite x y z).app K).app (op ⦋0⦌) T)) =
      SSet.π₀.mk (((homSpaceArrow X y z).app K).app (op ⦋0⦌)
        (((X.compSecond x y z).app K).app (op ⦋0⦌) T)) := by
  obtain ⟨h₂, h₀, h₁⟩ := homSpaceArrow_compSides T
  rw [h₁, h₀]
  rw [h₂] at h
  exact π₀_δ_one_eq_δ_zero (hX.isSegalSpace_curry_comp_evaluation K.unop) _ h

/-- **Composing before an arrow in the component of an identity keeps the component.** -/
theorem π₀_compComposite_eq_compFirst
    (h : SSet.π₀.mk (((homSpaceArrow X y z).app K).app (op ⦋0⦌)
        (((X.compSecond x y z).app K).app (op ⦋0⦌) T)) =
      SSet.π₀.mk (((X.curry.σ 0).app K).app (op ⦋0⦌) w)) :
    SSet.π₀.mk (((homSpaceArrow X x z).app K).app (op ⦋0⦌)
        (((X.compComposite x y z).app K).app (op ⦋0⦌) T)) =
      SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌)
        (((X.compFirst x y z).app K).app (op ⦋0⦌) T)) := by
  obtain ⟨h₂, h₀, h₁⟩ := homSpaceArrow_compSides T
  rw [h₁, h₂]
  rw [h₀] at h
  exact π₀_δ_one_eq_δ_two (hX.isSegalSpace_curry_comp_evaluation K.unop) _ h

end Arrows

end BraidedDualizability.FFT
