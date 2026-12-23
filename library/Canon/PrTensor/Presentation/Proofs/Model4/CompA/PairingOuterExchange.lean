import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingOver
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.ExchangeCoherence
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRow

/-!
# Outer actions of a pairing and composition along the preorder

The comparison of an outer action on a product of cells with the action on one factor commutes
with the exchanges: acting on a composite of two products is acting on the two composites of
factors. These are two of the laws of the interchange of the plane of a pairing.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.leftExchange_comparison`,
  `BraidedDualizability.BrTensModel.CentredPairing.rightExchange_comparison`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- The exchange of units on the left, followed by the left unitors, is the left unitor. -/
theorem unitExchangeLeft_lu (B : Collage k Q) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
    (X : B.Cell p q g) (Y : B.Cell q r g') :
    (unitExchangeLeft B g g' X Y).hom ≫ B.mulHom g g' (B.lu g X).hom (B.lu g' Y).hom =
      (B.lu (g.trans g') (B.mul g g' X Y)).hom := by
  rw [unitExchangeLeft, Iso.trans_hom, Collage.mulIso_hom, Iso.refl_hom, Collage.mulHom_id_right,
    Category.assoc, middleIso_hom]
  exact middleExchange_unit_left (cellArrow X) (cellArrow Y)

/-- The exchange of units on the right, followed by the right unitors, is the right unitor. -/
theorem unitExchangeRight_ru (B : Collage k Q) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
    (X : B.Cell p q g) (Y : B.Cell q r g') :
    (unitExchangeRight B g g' X Y).hom ≫ B.mulHom g g' (B.ru g X).hom (B.ru g' Y).hom =
      (B.ru (g.trans g') (B.mul g g' X Y)).hom := by
  rw [unitExchangeRight, Iso.trans_hom, Collage.mulIso_hom, Iso.refl_hom, Collage.mulHom_id_left,
    Category.assoc, middleIso_hom]
  exact middleExchange_unit_right (cellArrow X) (cellArrow Y)

namespace CentredPairing

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃] {X : CentredCollage k Q A₁ A₂}
  {Y : CentredCollage k Q A₂ A₃} {Z : CentredCollage k Q A₁ A₃} (T : CentredPairing X Y Z)
  {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g)
  (m' : X.collage.Cell q r g') (n' : Y.collage.Cell q r g')

/-- The comparison over `A₁` as a comparison of composites. -/
theorem outerLeft_productPair (a : A₁) :
    (T.outerLeft g a m n).hom = productPair T.prod le_rfl g (T.left p a).hom (𝟙 _) ≫
      T.prod.map g (𝟙 _) (Y.collage.lu g n).hom := by
  simp [outerLeft_hom, actHom, productPair, Collage.mulHom_id_right]

/-- The comparison over `A₃` as a comparison of composites. -/
theorem outerRight_productPair (e : A₃) :
    (T.outerRight g m n e).hom = productPair T.prod g le_rfl (𝟙 _) (T.right q e).hom ≫
      T.prod.map g (X.collage.ru g m).hom (𝟙 _) := by
  simp [outerRight_hom, actHom, productPair, Collage.mulHom_id_left]

/-- The exchange of the system of `A₁` on two products is that on the first factors, under the
comparisons of the action. -/
theorem leftExchange_comparison (a a' : A₁) :
    (Z.left.leftExchange g g' a a' (T.prod.obj g m n) (T.prod.obj g' m' n')).hom ≫
        productPair T.prod g g' (T.outerLeft g a m n).hom (T.outerLeft g' a' m' n').hom =
      Z.collage.mulLeft le_rfl (g.trans g') _ (T.prod.interchange g g' m n m' n').hom ≫
        (T.outerLeft (g.trans g') (a ⊗ a') (X.collage.mul g g' m m')
            (Y.collage.mul g g' n n')).hom ≫
          T.prod.map (g.trans g') (X.left.leftExchange g g' a a' m m').hom (𝟙 _) := by
  simp only [outerLeft_productPair]
  rw [productPair_map, reassoc_of% (T.leftExchange_over a a' (𝟙 (T.prod.obj g m n))
    (𝟙 (T.prod.obj g' m' n')))]
  rw [← Z.collage.mulHom_id_left, productPair_id, Category.assoc, T.prod.map_comp,
    reassoc_of% (mulHom_productPair T.prod le_rfl (g.trans g') (𝟙 ((Z.left.obj p).obj (a ⊗ a')))
      (T.prod.interchange g g' m n m' n').hom (T.left p (a ⊗ a')).hom (𝟙 _)),
    T.prod.map_comp, Category.id_comp, Category.comp_id, unitExchangeLeft_lu,
    X.collage.mulHom_id, Category.comp_id]

/-- The exchange of the system of `A₃` on two products is that on the second factors, under the
comparisons of the action. -/
theorem rightExchange_comparison (e e' : A₃) :
    (Z.right.rightExchange g g' (T.prod.obj g m n) (T.prod.obj g' m' n') e e').hom ≫
        productPair T.prod g g' (T.outerRight g m n e).hom (T.outerRight g' m' n' e').hom =
      Z.collage.mulRight (g.trans g') le_rfl (T.prod.interchange g g' m n m' n').hom _ ≫
        (T.outerRight (g.trans g') (X.collage.mul g g' m m') (Y.collage.mul g g' n n')
            (e ⊗ e')).hom ≫
          T.prod.map (g.trans g') (𝟙 _) (Y.right.rightExchange g g' n n' e e').hom := by
  simp only [outerRight_productPair]
  rw [productPair_map, reassoc_of% (T.rightExchange_over e e' (𝟙 (T.prod.obj g m n))
    (𝟙 (T.prod.obj g' m' n')))]
  rw [← Z.collage.mulHom_id_right, productPair_id, Category.assoc, T.prod.map_comp,
    reassoc_of% (mulHom_productPair T.prod (g.trans g') le_rfl
      (T.prod.interchange g g' m n m' n').hom (𝟙 ((Z.right.obj r).obj (e ⊗ e'))) (𝟙 _)
      (T.right r (e ⊗ e')).hom),
    T.prod.map_comp, Category.id_comp, Category.comp_id, unitExchangeRight_ru,
    Y.collage.mulHom_id, Category.comp_id]

end CentredPairing

end BraidedDualizability.BrTensModel

end
