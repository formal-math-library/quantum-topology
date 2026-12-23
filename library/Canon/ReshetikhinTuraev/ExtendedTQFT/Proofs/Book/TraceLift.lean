/-
The trace of a 2-cell on a product with one more factor.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# The trace with one more factor

* `PlanarBook.traceCell_lift`: the trace of a 2-cell on the last `n` of `n + 1` factors is the
  bubble with the trace of the 2-cell on one side.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.PlanarBook

/-- A 2-cell next to an identity, between a unit and a counit. -/
theorem leftTensorUnit_comp {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) (Z : B)
    {X Y : B} {f : X ⟶ Y} {g g' : Y ⟶ X} (p : 𝟙 X ⟶ f ≫ g) (b : g ⟶ g') (q : f ≫ g' ⟶ 𝟙 X) :
    S.leftTensorUnit Z p ≫ S.tensorHom (𝟙 Z) f ◁ tensorMap₂ S.tensor (𝟙 (𝟙 Z)) b ≫
        S.leftTensorCounit Z q =
      (S.tensorIdIso Z X).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (p ≫ f ◁ b ≫ q) ≫
        (S.tensorIdIso Z X).hom := by
  have h := BordismPresentation.Planar.tensorMap₂_whiskerLeft_right S (X := Z) f b
  have hp := tensorMap₂_comp S.tensor (𝟙 (𝟙 Z)) (𝟙 (𝟙 Z)) p (f ◁ b ≫ q)
  have hq := tensorMap₂_comp S.tensor (𝟙 (𝟙 Z)) (𝟙 (𝟙 Z)) (f ◁ b) q
  rw [Category.comp_id] at hp hq
  rw [hp, hq, h]
  simp only [TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit, Category.assoc]

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N) {n : ℕ}

/-- The trace of a 2-cell on the last `n` of `n + 1` factors is a bubble with its trace on one
side. -/
theorem traceCell_lift (b : product D n ≅ product D n) :
    traceCell D (lift D b).hom = D.bubble (𝟙 _) (traceCell D b.hom) := by
  have h := leftTensorUnit_comp N.monoidal.toTensorAssociator D.obj (split D n) b.hom (join D n)
  have e : traceCell D (lift D b).hom = D.epsilonDagger ⊗≫
      D.comul ◁ (N.monoidal.leftTensorUnit D.obj (split D n) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (coproduct D n) ◁
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) b.hom ≫
        N.monoidal.leftTensorCounit D.obj (join D n)) ▷ D.mul ⊗≫ D.epsilon := by
    change (D.epsilonDagger ⊗≫ D.comul ◁ N.monoidal.leftTensorUnit D.obj (split D n) ▷ D.mul ⊗≫
        𝟙 ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (coproduct D n)) ≫
          N.monoidal.tensorHom (𝟙 D.obj) (product D n) ≫ D.mul)) ≫
      (D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (coproduct D n)) ◁
        (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) b.hom ▷ D.mul) ≫
      𝟙 ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (coproduct D n)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (product D n) ≫ D.mul) ⊗≫
      D.comul ◁ N.monoidal.leftTensorCounit D.obj (join D n) ▷ D.mul ⊗≫ D.epsilon = _
    bicategory
  rw [e, h, ModularObjectData.bubble]
  simp only [traceCell]
  bicategory

end FurtherProofs.PlanarBook
