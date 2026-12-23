/-
Restrictions of modules over the loops of a presentation.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Universal
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Res
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.LoopCentral

/-!
# Restrictions of modules over loops

Let `g` go out of the vector spaces and be paired with `f`. The vector spaces are symmetric and
the central functors of a loop agree, so every left module category over a loop `g ≫ f'` restricts
to a cell from `f'` to `f`.

* `BraidedDualizability.AdjointOne.exists_restriction_label`: the restriction.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.AdjointOne

open Reading LevelOne

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B}
  {i : (oneLabels P).Bicat C₀} {f : i ⟶ vectObj P C₀} {g : vectObj P C₀ ⟶ i}
  (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
    (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence]

/-- Every left module category over a loop `g ≫ f'` restricts to a cell from `f'` to `f`. -/
theorem exists_restriction_label (f' : i ⟶ vectObj P C₀)
    (N : CenteredBimod (labelProduct g f').1
      ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1) :
    ∃ J : Canon.CenteredBimodule (alg ((oneLabels P).label C₀ f').1)
        (alg ((oneLabels P).label C₀ f).1),
      Nonempty (Restriction h (algComposition (labelComposite g f')) J (centered N).carrier) := by
  obtain ⟨e, he⟩ := exists_loopCentralIso (k := k) (labelProduct g f').1
  let M := centered N
  let N' : Canon.PresentableLinearCategory.{u, u, u + 1} k :=
    { carrier := M.carrier
      isLocallyPresentable := M.isLocallyPresentable }
  let _ : MonoidalLeftAction (alg (labelProduct g f').1).carrier N'.carrier := M.leftAction
  exact @exists_restriction _ _ _ _ _ _ _ _ h _ (algComposition (labelComposite g f')) N' _
    vect_symmetry e he
    (fun t => ⟨(M.bimodule.left_actionLeft t).additive, (M.bimodule.left_actionLeft t).linear,
      M.preservesColimits_left t⟩)
    (fun n => ⟨(M.bimodule.left_actionRight n).additive, (M.bimodule.left_actionRight n).linear,
      M.preservesColimits_left' n⟩)

end BraidedDualizability.AdjointOne

end
