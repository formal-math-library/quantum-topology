import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingMiddle
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingOuterExchange
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRow

/-!
# The balancing of a pairing and composition along the preorder

An exchange on the right followed by crossings back is the crossing back of the composite followed
by the exchange on the left. Hence moving an object of the middle category of a pairing from the
first factor of a product to the second commutes with composition along the preorder: the third law
of the interchange of the plane of a pairing.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_cross`: exchanges and crossings.
* `BraidedDualizability.BrTensModel.CentredPairing.balance_exchange`: balancing and exchange.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- An exchange on the right followed by the crossings back of the factors is the crossing back
of the composite followed by the exchange on the left. -/
theorem CentralSystem.rightExchange_cross {B : Collage k Q} {A : Type (u + 1)} [Category.{u} A]
    [MonoidalCategory A] [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
    (S : CentralSystem B A br) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (X : B.Cell p q g)
    (Y : B.Cell q r g') (b b' : A) :
    (S.rightExchange g g' X Y b b').hom ≫
        B.mulHom g g' (S.cross g b X).inv (S.cross g' b' Y).inv =
      (S.cross (g.trans g') (b ⊗ b') (B.mul g g' X Y)).inv ≫
        (S.leftExchange g g' b b' X Y).hom := by
  have e : B.mulIso le_rfl (g.trans g') (S.μ p b b') (Iso.refl _) ≪≫
      S.cross (g.trans g') (b ⊗ b') (B.mul g g' X Y) =
      B.assoc le_rfl le_rfl (g.trans g') ((S.obj p).obj b) ((S.obj p).obj b') _ ≪≫
        B.mulIso le_rfl (g.trans g') (Iso.refl _) (S.cross (g.trans g') b' (B.mul g g' X Y)) ≪≫
          (B.assoc le_rfl (g.trans g') le_rfl _ _ _).symm ≪≫
            B.mulIso (g.trans g') le_rfl (S.cross (g.trans g') b (B.mul g g' X Y)) (Iso.refl _) ≪≫
              B.assoc (g.trans g') le_rfl le_rfl _ ((S.obj r).obj b) ((S.obj r).obj b') ≪≫
                B.mulIso (g.trans g') le_rfl (Iso.refl _) (S.μ r b b') := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Collage.mulIso_hom, Iso.refl_hom,
      Collage.mulHom_id_right, Collage.mulHom_id_left]
    exact S.cross_tensor (g.trans g') b b' _
  have c : ∀ a : A, (S.cross (g.trans g') a (B.mul g g' X Y)).inv =
      (B.assoc g g' le_rfl X Y ((S.obj r).obj a)).hom ≫ B.mulLeft g g' X (S.cross g' a Y).inv ≫
        (B.assoc g le_rfl g' X ((S.obj q).obj a) Y).inv ≫ B.mulRight g g' (S.cross g a X).inv Y ≫
          (B.assoc le_rfl g g' ((S.obj p).obj a) X Y).hom := fun a ↦ by
    have h : S.cross (g.trans g') a (B.mul g g' X Y) =
        (B.assoc le_rfl g g' ((S.obj p).obj a) X Y).symm ≪≫
          B.mulIso g g' (S.cross g a X) (Iso.refl Y) ≪≫
            B.assoc g le_rfl g' X ((S.obj q).obj a) Y ≪≫
              B.mulIso g g' (Iso.refl X) (S.cross g' a Y) ≪≫
                (B.assoc g g' le_rfl X Y ((S.obj r).obj a)).symm := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Collage.mulIso_hom, Iso.refl_hom,
        Collage.mulHom_id_right, Collage.mulHom_id_left]
      exact S.cross_comp g g' a X Y
    rw [h]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    simp only [Collage.mulIso, Iso.refl_inv, Collage.mulHom_id_right, Collage.mulHom_id_left]
  have e' := congrArg Iso.inv e
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, ← cancel_mono
    (B.mulIso le_rfl (g.trans g') (S.μ p b b') (Iso.refl _)).hom, Iso.inv_hom_id,
    Category.comp_id] at e'
  rw [e', rightExchange, leftExchange, Iso.trans_hom, Iso.trans_hom, middleIso_hom, middleIso_hom,
    Collage.mulIso_hom, Category.assoc]
  simp only [Category.assoc, Collage.mulIso, Iso.refl_inv, Iso.refl_hom, Iso.symm_hom,
    Collage.mulHom_comp_assoc, Category.comp_id, Iso.hom_inv_id, Collage.mulHom_id,
    Category.id_comp]
  refine congrArg (_ ≫ ·) ?_
  simp only [Collage.mulHom_id_right, Collage.mulHom_id_left, c]
  exact middleExchange_crossing (B := CollagePoints B) (F := cellArrow X) (G := cellArrow Y)
    (u₀ := cellArrow ((S.obj p).obj b)) (v₀ := cellArrow ((S.obj p).obj b'))
    (u₁ := cellArrow ((S.obj q).obj b)) (v₁ := cellArrow ((S.obj q).obj b'))
    (u₂ := cellArrow ((S.obj r).obj b)) (v₂ := cellArrow ((S.obj r).obj b'))
    ⟨(S.cross g b X).hom, (S.cross g b X).inv, (S.cross g b X).hom_inv_id,
      (S.cross g b X).inv_hom_id⟩
    ⟨(S.cross g' b Y).hom, (S.cross g' b Y).inv, (S.cross g' b Y).hom_inv_id,
      (S.cross g' b Y).inv_hom_id⟩
    ⟨(S.cross g b' X).hom, (S.cross g b' X).inv, (S.cross g b' X).hom_inv_id,
      (S.cross g b' X).inv_hom_id⟩
    ⟨(S.cross g' b' Y).hom, (S.cross g' b' Y).inv, (S.cross g' b' Y).hom_inv_id,
      (S.cross g' b' Y).inv_hom_id⟩

namespace CentredPairing

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃] {X : CentredCollage k Q A₁ A₂}
  {Y : CentredCollage k Q A₂ A₃} {Z : CentredCollage k Q A₁ A₃} (T : CentredPairing X Y Z)
  {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g)
  (m' : X.collage.Cell q r g') (n' : Y.collage.Cell q r g')

/-- The balancing, unfolded. -/
theorem balance_hom (b : A₂) :
    (T.balance g m b n).hom = T.prod.map g (𝟙 _) (Y.collage.ru g n).inv ≫
      (T.prod.interchange g le_rfl m n _ _).inv ≫
        Z.collage.mulLeft g le_rfl _ (T.middle q b).hom ≫
          (T.prod.interchange g le_rfl m n _ _).hom ≫
            T.prod.map g (X.collage.ru g m).hom (Y.left.cross g b n).inv := by
  simp [balance, actIso, CollageProduct.mapIso, Collage.mulLeft]

/-- The balancing commutes with the exchanges of composition along the preorder. -/
theorem balance_exchange (b b' : A₂) :
    T.prod.map (g.trans g') (X.right.rightExchange g g' m m' b b').hom (𝟙 _) ≫
        (T.prod.interchange g g' _ n _ n').inv ≫
          productPair T.prod g g' (T.balance g m b n).hom (T.balance g' m' b' n').hom =
      (T.balance (g.trans g') (X.collage.mul g g' m m') (b ⊗ b')
          (Y.collage.mul g g' n n')).hom ≫
        T.prod.map (g.trans g') (𝟙 _) (Y.left.leftExchange g g' b b' n n').hom := by
  have hru : (Y.collage.ru (g.trans g') _).inv ≫ (unitExchangeRight Y.collage g g' n n').hom =
      Y.collage.mulHom g g' (Y.collage.ru g n).inv (Y.collage.ru g' n').inv := by
    rw [← cancel_mono (Y.collage.mulIso g g' (Y.collage.ru g n) (Y.collage.ru g' n')).hom,
      Collage.mulIso_hom, Category.assoc, unitExchangeRight_ru, Iso.inv_hom_id,
      Y.collage.mulHom_comp,
      Iso.inv_hom_id, Iso.inv_hom_id, Y.collage.mulHom_id]
  have hF : T.prod.map (g.trans g') (X.right.rightExchange g g' m m' b b').hom
      (unitExchangeRight Y.collage g g' n n').hom ≫ (T.prod.interchange g g' _ _ _ _).inv ≫
        Z.collage.mulHom g g' (T.prod.interchange g le_rfl m n _ _).inv
          (T.prod.interchange g' le_rfl m' n' _ _).inv =
      (T.prod.interchange (g.trans g') le_rfl _ _ _ _).inv ≫
        Z.collage.mulRight (g.trans g') le_rfl (T.prod.interchange g g' m n m' n').inv _ ≫
          (T.firstExchange g g' m n m' n' b b').hom := by
    have e : (T.firstExchange g g' m n m' n' b b').hom ≫ _ = _ ≫ _ :=
      T.firstExchange_over g g' m n m' n' b b'
    simp only [productPair, Collage.mulHom_id, Category.id_comp, Category.assoc] at e
    rw [← cancel_epi (T.prod.interchange (g.trans g') le_rfl _ _ _ _).hom,
      ← cancel_epi (Z.collage.mulIso (g.trans g') le_rfl
        (T.prod.interchange g g' m n m' n') (Iso.refl _)).hom, Collage.mulIso_hom, Iso.refl_hom,
      ← reassoc_of% e]
    simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Collage.mulHom_comp,
      Collage.mulHom_id_right, ← Collage.mulRight_comp_assoc]
    simp [Collage.mulRight]
  have hS : (T.secondExchange g g' m n m' n' b b').hom ≫ _ = _ ≫ _ :=
    T.secondExchange_over g g' m n m' n' b b'
  simp only [productPair, Collage.mulHom_id, Category.id_comp, Category.assoc] at hS
  simp only [balance_hom, productPair]
  rw [← Z.collage.mulHom_comp_assoc, ← Z.collage.mulHom_comp_assoc,
    ← Z.collage.mulHom_comp_assoc, ← Z.collage.mulHom_comp_assoc]
  have nI : (T.prod.interchange g g' (X.collage.mul g le_rfl m ((X.right.obj q).obj b)) n
      (X.collage.mul g' le_rfl m' ((X.right.obj r).obj b')) n').inv ≫
      Z.collage.mulHom g g' (T.prod.map g (𝟙 _) (Y.collage.ru g n).inv)
        (T.prod.map g' (𝟙 _) (Y.collage.ru g' n').inv) =
      T.prod.map (g.trans g') (𝟙 _)
          (Y.collage.mulHom g g' (Y.collage.ru g n).inv (Y.collage.ru g' n').inv) ≫
        (T.prod.interchange g g' _ _ _ _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ← X.collage.mulHom_id g g']
    exact T.prod.interchange_naturality g g' _ _ _ _
  rw [reassoc_of% nI, T.prod.map_comp_assoc, Category.comp_id, Category.id_comp, ← hru,
    ← Category.id_comp (X.right.rightExchange g g' m m' b b').hom, ← T.prod.map_comp_assoc,
    reassoc_of% hF, reassoc_of% (T.middle_exchange g g' m n m' n' b b')]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [T.prod.interchange_naturality g g', reassoc_of% hS, T.prod.map_comp, T.prod.map_comp,
    unitExchangeRight_ru, Y.left.rightExchange_cross g g' n n' b b', Category.comp_id,
    Collage.mulHom_id_right]
  rw [← reassoc_of% Z.collage.exchange, ← Z.collage.mulRight_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulRight]

end CentredPairing

end BraidedDualizability.BrTensModel

end
