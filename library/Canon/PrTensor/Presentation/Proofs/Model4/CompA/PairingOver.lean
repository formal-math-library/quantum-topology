import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairOver
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.Pairing

/-!
# Structure maps of a pairing over pairs of maps

In a pairing of centred collages the tensor constraints, the crossings and the exchanges of the
outer systems of the target lie over pairs of those of the two factors, one of the two being made
of unitors. Crossings of products lie over the pairs they are made of.

## Main definitions

* `BraidedDualizability.BrTensModel.unitCrossIso`: the crossing with units, as an isomorphism.
* `BraidedDualizability.BrTensModel.unitExchangeLeft`,
  `BraidedDualizability.BrTensModel.unitExchangeRight`: the exchanges along these crossings.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.leftExchange_over`,
  `BraidedDualizability.BrTensModel.CentredPairing.rightExchange_over`: exchanges of outer systems.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' C : Collage k Q}

/-- The crossing of a cell with units, as an isomorphism. -/
def unitCrossIso (B : Collage k Q) {p q : Q} (g : p ≤ q) (X : B.Cell p q g) :
    B.mul le_rfl g (B.unit p) X ≅ B.mul g le_rfl X (B.unit q) :=
  B.lu g X ≪≫ (B.ru g X).symm

/-- Two units acting on the left of a composite act on the two factors. -/
def unitExchangeLeft (B : Collage k Q) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (X : B.Cell p q g)
    (Y : B.Cell q r g') :
    B.mul le_rfl (g.trans g') (B.unit p) (B.mul g g' X Y) ≅
      B.mul g g' (B.mul le_rfl g (B.unit p) X) (B.mul le_rfl g' (B.unit q) Y) :=
  B.mulIso le_rfl (g.trans g') (B.lu le_rfl (B.unit p)).symm (Iso.refl _) ≪≫
    middleIso (B.unit p) (unitCrossIso B g X) Y

/-- Two units acting on the right of a composite act on the two factors. -/
def unitExchangeRight (B : Collage k Q) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (X : B.Cell p q g)
    (Y : B.Cell q r g') :
    B.mul (g.trans g') le_rfl (B.mul g g' X Y) (B.unit r) ≅
      B.mul g g' (B.mul g le_rfl X (B.unit q)) (B.mul g' le_rfl Y (B.unit r)) :=
  B.mulIso (g.trans g') le_rfl (Iso.refl _) (B.lu le_rfl (B.unit r)).symm ≪≫
    middleIso X (unitCrossIso B g' Y).symm (B.unit r)

/-- A crossing of products lies over its two crossings. -/
theorem pairCross_over (Φ : CollageProduct B B' C) {p q : Q} (g : p ≤ q)
    {x : B.Cell p p le_rfl} {y : B'.Cell p p le_rfl} {m : B.Cell p q g} {n : B'.Cell p q g}
    {x' : B.Cell q q le_rfl} {y' : B'.Cell q q le_rfl}
    (s : B.mul le_rfl g x m ⟶ B.mul g le_rfl m x')
    (t : B'.mul le_rfl g y n ⟶ B'.mul g le_rfl n y') :
    ProductLiesOver Φ (productPair Φ le_rfl g (𝟙 _) (𝟙 _)) (productPair Φ g le_rfl (𝟙 _) (𝟙 _))
      (pairCross Φ g s t) s t := by
  unfold ProductLiesOver pairCross
  rw [productPair_id, productPair_id]
  simp

namespace CentredPairing

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃] {X : CentredCollage k Q A₁ A₂}
  {Y : CentredCollage k Q A₂ A₃} {Z : CentredCollage k Q A₁ A₃} (T : CentredPairing X Y Z)

/-- The tensor constraint of the system of `A₁` lies over that of the first factor. -/
theorem left_μ_over (q : Q) (a a' : A₁) :
    ProductLiesOver T.prod (productPair T.prod le_rfl le_rfl (T.left q a).hom (T.left q a').hom)
      (T.left q (a ⊗ a')).hom (Z.left.μ q a a').hom (X.left.μ q a a').hom
      (Y.collage.lu le_rfl (Y.collage.unit q)).hom := by
  unfold ProductLiesOver productPair
  rw [Category.assoc]
  exact (T.left_tensor q a a').symm

/-- The tensor constraint of the system of `A₃` lies over that of the second factor. -/
theorem right_μ_over (q : Q) (e e' : A₃) :
    ProductLiesOver T.prod (productPair T.prod le_rfl le_rfl (T.right q e).hom (T.right q e').hom)
      (T.right q (e ⊗ e')).hom (Z.right.μ q e e').hom
      (X.collage.lu le_rfl (X.collage.unit q)).hom (Y.right.μ q e e').hom := by
  unfold ProductLiesOver productPair
  rw [Category.assoc]
  exact (T.right_tensor q e e').symm

/-- The crossing of the system of `A₁` lies over that of the first factor. -/
theorem left_cross_over {p q : Q} (g : p ≤ q) (a : A₁) {m : X.collage.Cell p q g}
    {n : Y.collage.Cell p q g} {W : Z.collage.Cell p q g} (c : W ⟶ T.prod.obj g m n) :
    ProductLiesOver T.prod (productPair T.prod le_rfl g (T.left p a).hom c)
      (productPair T.prod g le_rfl c (T.left q a).hom) (Z.left.cross g a W).hom
      (X.left.cross g a m).hom (unitCrossIso Y.collage g n).hom := by
  have e := T.left_cross g a m n
  simp only [pairCross, ← Category.assoc, Iso.comp_inv_eq] at e
  unfold ProductLiesOver productPair
  rw [Collage.mulHom, Collage.mulHom, ← Z.collage.exchange le_rfl g (T.left p a).hom c]
  simp only [Category.assoc] at e ⊢
  rw [← Category.assoc, ← Z.left.cross_naturality_right g a c, Category.assoc]
  exact congrArg (_ ≫ ·) e.symm

/-- The crossing of the system of `A₃` lies over that of the second factor. -/
theorem right_cross_over {p q : Q} (g : p ≤ q) (e : A₃) {m : X.collage.Cell p q g}
    {n : Y.collage.Cell p q g} {W : Z.collage.Cell p q g} (c : W ⟶ T.prod.obj g m n) :
    ProductLiesOver T.prod (productPair T.prod le_rfl g (T.right p e).hom c)
      (productPair T.prod g le_rfl c (T.right q e).hom) (Z.right.cross g e W).hom
      (unitCrossIso X.collage g m).hom (Y.right.cross g e n).hom := by
  have h := T.right_cross g e m n
  simp only [pairCross, ← Category.assoc, Iso.comp_inv_eq] at h
  unfold ProductLiesOver productPair
  rw [Collage.mulHom, Collage.mulHom, ← Z.collage.exchange le_rfl g (T.right p e).hom c]
  simp only [Category.assoc] at h ⊢
  rw [← Category.assoc, ← Z.right.cross_naturality_right g e c, Category.assoc]
  exact congrArg (_ ≫ ·) h.symm

variable {p q r : Q} {g : p ≤ q} {g' : q ≤ r} {m : X.collage.Cell p q g}
  {n : Y.collage.Cell p q g} {m' : X.collage.Cell q r g'} {n' : Y.collage.Cell q r g'}
  {W : Z.collage.Cell p q g} {W' : Z.collage.Cell q r g'}

/-- The exchange of the system of `A₁` lies over that of the first factor. -/
theorem leftExchange_over (a a' : A₁) (c : W ⟶ T.prod.obj g m n)
    (c' : W' ⟶ T.prod.obj g' m' n') :
    ProductLiesOver T.prod
      (productPair T.prod le_rfl (g.trans g') (T.left p (a ⊗ a')).hom
        (productPair T.prod g g' c c'))
      (productPair T.prod g g' (productPair T.prod le_rfl g (T.left p a).hom c)
        (productPair T.prod le_rfl g' (T.left q a').hom c'))
      (Z.left.leftExchange g g' a a' W W').hom (X.left.leftExchange g g' a a' m m').hom
      (unitExchangeLeft Y.collage g g' n n').hom :=
  (ProductLiesOver.mulHom (ProductLiesOver.symm (T.left_μ_over p a a'))
      (ProductLiesOver.refl _)).comp
    (ProductLiesOver.middleIso _ _ _ _ _ _ (T.left_cross_over g a' c))

/-- The exchange of the system of `A₃` lies over that of the second factor. -/
theorem rightExchange_over (e e' : A₃) (c : W ⟶ T.prod.obj g m n)
    (c' : W' ⟶ T.prod.obj g' m' n') :
    ProductLiesOver T.prod
      (productPair T.prod (g.trans g') le_rfl (productPair T.prod g g' c c')
        (T.right r (e ⊗ e')).hom)
      (productPair T.prod g g' (productPair T.prod g le_rfl c (T.right q e).hom)
        (productPair T.prod g' le_rfl c' (T.right r e').hom))
      (Z.right.rightExchange g g' W W' e e').hom (unitExchangeRight X.collage g g' m m').hom
      (Y.right.rightExchange g g' n n' e e').hom :=
  (ProductLiesOver.mulHom (ProductLiesOver.refl _)
      (ProductLiesOver.symm (T.right_μ_over r e e'))).comp
    (ProductLiesOver.middleIso _ _ _ _ _ _ (ProductLiesOver.symm (T.right_cross_over g' e c')))

end CentredPairing

end BraidedDualizability.BrTensModel

end
