import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingOver

/-!
# The middle category of a pairing

The two systems of the middle category of a pairing act on products of cells through crossings of
products. Their exchanges lie over pairs of exchanges of the factors, and the comparison of the two
systems carries one exchange to the other.

## Main definitions

* `BraidedDualizability.BrTensModel.pairCrossIso`: a crossing of products as an isomorphism.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.middle_exchange`: the comparison commutes with
  the exchanges.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' C : Collage k Q}

/-- A crossing of products, as an isomorphism. -/
def pairCrossIso (Φ : CollageProduct B B' C) {p q : Q} (g : p ≤ q)
    {x : B.Cell p p le_rfl} {y : B'.Cell p p le_rfl} {m : B.Cell p q g} {n : B'.Cell p q g}
    {x' : B.Cell q q le_rfl} {y' : B'.Cell q q le_rfl}
    (s : B.mul le_rfl g x m ≅ B.mul g le_rfl m x')
    (t : B'.mul le_rfl g y n ≅ B'.mul g le_rfl n y') :
    C.mul le_rfl g (Φ.obj le_rfl x y) (Φ.obj g m n) ≅
      C.mul g le_rfl (Φ.obj g m n) (Φ.obj le_rfl x' y') :=
  Φ.interchange le_rfl g x y m n ≪≫ Φ.mapIso g s t ≪≫ (Φ.interchange g le_rfl m n x' y').symm

/-- Exchanges of middle factors are natural in the four factors and in the crossing. -/
theorem middleIso_naturality {a b c c' d e : Q} {hab : a ≤ b} {hbc : b ≤ c} {hcd : c ≤ d}
    {hbc' : b ≤ c'} {hc'd : c' ≤ d} {hde : d ≤ e} {U W : C.Cell a b hab} (φ : U ⟶ W)
    {V R : C.Cell b c hbc} (χ : V ⟶ R) {X S : C.Cell c d hcd} (η : X ⟶ S)
    {V' R' : C.Cell b c' hbc'} (χ' : V' ⟶ R') {X' S' : C.Cell c' d hc'd} (η' : X' ⟶ S')
    {Z Z' : C.Cell d e hde} (ι : Z ⟶ Z') (γ : C.mul hbc hcd V X ≅ C.mul hbc' hc'd V' X')
    (γ' : C.mul hbc hcd R S ≅ C.mul hbc' hc'd R' S')
    (w : C.mulHom hbc hcd χ η ≫ γ'.hom = γ.hom ≫ C.mulHom hbc' hc'd χ' η') :
    C.mulHom (hab.trans hbc) (hcd.trans hde) (C.mulHom hab hbc φ χ) (C.mulHom hcd hde η ι) ≫
        (middleIso W γ' Z').hom =
      (middleIso U γ Z).hom ≫ C.mulHom (hab.trans hbc') (hc'd.trans hde)
        (C.mulHom hab hbc' φ χ') (C.mulHom hc'd hde η' ι) := by
  rw [middleIso_hom, middleIso_hom]
  exact middleExchange_naturality (B := CollagePoints C) (f := cellArrow U) (f' := cellArrow W) φ
    (g := cellArrow V) (k := cellArrow R) χ (h := cellArrow X) (l := cellArrow S) η
    (g' := cellArrow V') (k' := cellArrow R') χ' (h' := cellArrow X') (l' := cellArrow S') η'
    (i := cellArrow Z) (i' := cellArrow Z') ι γ.hom γ'.hom w

namespace CentredPairing

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃] {X : CentredCollage k Q A₁ A₂}
  {Y : CentredCollage k Q A₂ A₃} {Z : CentredCollage k Q A₁ A₃} (T : CentredPairing X Y Z)

/-- The tensor constraint of the first image of the middle category. -/
def firstμ (q : Q) (b b' : A₂) :
    Z.collage.mul le_rfl le_rfl (T.prod.obj le_rfl ((X.right.obj q).obj b) (Y.collage.unit q))
        (T.prod.obj le_rfl ((X.right.obj q).obj b') (Y.collage.unit q)) ≅
      T.prod.obj le_rfl ((X.right.obj q).obj (b ⊗ b')) (Y.collage.unit q) :=
  T.prod.interchange le_rfl le_rfl _ _ _ _ ≪≫
    T.prod.mapIso le_rfl (X.right.μ q b b') (Y.collage.lu le_rfl (Y.collage.unit q))

/-- The tensor constraint of the second image of the middle category. -/
def secondμ (q : Q) (b b' : A₂) :
    Z.collage.mul le_rfl le_rfl (T.prod.obj le_rfl (X.collage.unit q) ((Y.left.obj q).obj b))
        (T.prod.obj le_rfl (X.collage.unit q) ((Y.left.obj q).obj b')) ≅
      T.prod.obj le_rfl (X.collage.unit q) ((Y.left.obj q).obj (b ⊗ b')) :=
  T.prod.interchange le_rfl le_rfl _ _ _ _ ≪≫
    T.prod.mapIso le_rfl (X.collage.lu le_rfl (X.collage.unit q)) (Y.left.μ q b b')

variable {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : X.collage.Cell p q g)
  (n : Y.collage.Cell p q g) (m' : X.collage.Cell q r g') (n' : Y.collage.Cell q r g')

/-- The exchange of the first image of the middle category on two products. -/
def firstExchange (b b' : A₂) :
    Z.collage.mul (g.trans g') le_rfl (Z.collage.mul g g' (T.prod.obj g m n) (T.prod.obj g' m' n'))
        (T.prod.obj le_rfl ((X.right.obj r).obj (b ⊗ b')) (Y.collage.unit r)) ≅
      Z.collage.mul g g'
        (Z.collage.mul g le_rfl (T.prod.obj g m n)
          (T.prod.obj le_rfl ((X.right.obj q).obj b) (Y.collage.unit q)))
        (Z.collage.mul g' le_rfl (T.prod.obj g' m' n')
          (T.prod.obj le_rfl ((X.right.obj r).obj b') (Y.collage.unit r))) :=
  Z.collage.mulIso (g.trans g') le_rfl (Iso.refl _) (T.firstμ r b b').symm ≪≫
    middleIso (T.prod.obj g m n)
      (pairCrossIso T.prod g' (X.right.cross g' b m') (unitCrossIso Y.collage g' n')).symm _

/-- The exchange of the second image of the middle category on two products. -/
def secondExchange (b b' : A₂) :
    Z.collage.mul (g.trans g') le_rfl (Z.collage.mul g g' (T.prod.obj g m n) (T.prod.obj g' m' n'))
        (T.prod.obj le_rfl (X.collage.unit r) ((Y.left.obj r).obj (b ⊗ b'))) ≅
      Z.collage.mul g g'
        (Z.collage.mul g le_rfl (T.prod.obj g m n)
          (T.prod.obj le_rfl (X.collage.unit q) ((Y.left.obj q).obj b)))
        (Z.collage.mul g' le_rfl (T.prod.obj g' m' n')
          (T.prod.obj le_rfl (X.collage.unit r) ((Y.left.obj r).obj b'))) :=
  Z.collage.mulIso (g.trans g') le_rfl (Iso.refl _) (T.secondμ r b b').symm ≪≫
    middleIso (T.prod.obj g m n)
      (pairCrossIso T.prod g' (unitCrossIso X.collage g' m') (Y.left.cross g' b n')).symm _

/-- The first exchange lies over the exchange of the first factor. -/
theorem firstExchange_over (b b' : A₂) :
    ProductLiesOver T.prod
      (productPair T.prod (g.trans g') le_rfl (productPair T.prod g g' (𝟙 _) (𝟙 _)) (𝟙 _))
      (productPair T.prod g g' (productPair T.prod g le_rfl (𝟙 _) (𝟙 _))
        (productPair T.prod g' le_rfl (𝟙 _) (𝟙 _)))
      (T.firstExchange g g' m n m' n' b b').hom
      (X.right.rightExchange g g' m m' b b').hom
      (unitExchangeRight Y.collage g g' n n').hom := by
  refine ProductLiesOver.comp (ProductLiesOver.mulHom (ProductLiesOver.refl _)
      (ProductLiesOver.symm ?_))
    (ProductLiesOver.middleIso _ _ _ _ _ _ (ProductLiesOver.symm (pairCross_over T.prod g' _ _)))
  unfold ProductLiesOver
  rw [productPair_id, Category.comp_id]
  rfl

/-- The second exchange lies over the exchange of the second factor. -/
theorem secondExchange_over (b b' : A₂) :
    ProductLiesOver T.prod
      (productPair T.prod (g.trans g') le_rfl (productPair T.prod g g' (𝟙 _) (𝟙 _)) (𝟙 _))
      (productPair T.prod g g' (productPair T.prod g le_rfl (𝟙 _) (𝟙 _))
        (productPair T.prod g' le_rfl (𝟙 _) (𝟙 _)))
      (T.secondExchange g g' m n m' n' b b').hom
      (unitExchangeRight X.collage g g' m m').hom
      (Y.left.rightExchange g g' n n' b b').hom := by
  refine ProductLiesOver.comp (ProductLiesOver.mulHom (ProductLiesOver.refl _)
      (ProductLiesOver.symm ?_))
    (ProductLiesOver.middleIso _ _ _ _ _ _ (ProductLiesOver.symm (pairCross_over T.prod g' _ _)))
  unfold ProductLiesOver
  rw [productPair_id, Category.comp_id]
  rfl

/-- The comparison of the two images of the middle category carries the first exchange to the
second. -/
theorem middle_exchange (b b' : A₂) :
    (T.firstExchange g g' m n m' n' b b').hom ≫
        Z.collage.mulHom g g' (Z.collage.mulLeft g le_rfl _ (T.middle q b).hom)
          (Z.collage.mulLeft g' le_rfl _ (T.middle r b').hom) =
      Z.collage.mulLeft (g.trans g') le_rfl _ (T.middle r (b ⊗ b')).hom ≫
        (T.secondExchange g g' m n m' n' b b').hom := by
  have hμ : (T.firstμ r b b').inv ≫
      Z.collage.mulHom le_rfl le_rfl (T.middle r b).hom (T.middle r b').hom =
      (T.middle r (b ⊗ b')).hom ≫ (T.secondμ r b b').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [firstμ, secondμ, Iso.trans_hom, Category.assoc]
    exact T.middle_tensor r b b'
  have hc : Z.collage.mulHom g' le_rfl (𝟙 (T.prod.obj g' m' n')) (T.middle r b).hom ≫
      (pairCrossIso T.prod g' (unitCrossIso X.collage g' m') (Y.left.cross g' b n')).inv =
      (pairCrossIso T.prod g' (X.right.cross g' b m') (unitCrossIso Y.collage g' n')).inv ≫
        Z.collage.mulHom le_rfl g' (T.middle q b).hom (𝟙 (T.prod.obj g' m' n')) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Collage.mulHom_id_left,
      Collage.mulHom_id_right]
    exact (T.middle_cross g' b m' n').symm
  have n₁ := middleIso_naturality (C := Z.collage) (hab := g) (hde := le_refl r)
    (𝟙 (T.prod.obj g m n)) (𝟙 (T.prod.obj g' m' n')) (T.middle r b).hom (T.middle q b).hom
    (𝟙 (T.prod.obj g' m' n')) (T.middle r b').hom
    (pairCrossIso T.prod g' (X.right.cross g' b m') (unitCrossIso Y.collage g' n')).symm
    (pairCrossIso T.prod g' (unitCrossIso X.collage g' m') (Y.left.cross g' b n')).symm hc
  rw [firstExchange, secondExchange, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    Collage.mulIso_hom, Collage.mulIso_hom, Iso.refl_hom, ← Z.collage.mulHom_id_left g le_rfl,
    ← Z.collage.mulHom_id_left g' le_rfl, ← Z.collage.mulHom_id_left (g.trans g') le_rfl,
    ← n₁, Z.collage.mulHom_comp_assoc, Z.collage.mulHom_comp_assoc, Z.collage.mulHom_id,
    Iso.symm_hom, Iso.symm_hom, hμ]

end CentredPairing

end BraidedDualizability.BrTensModel

end
