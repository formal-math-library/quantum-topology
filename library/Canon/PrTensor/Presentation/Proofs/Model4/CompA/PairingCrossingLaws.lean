import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingMiddleExchange

/-!
# The laws of the interchange of a pairing where the factors meet

Composition along the preorder in the plane of a pairing exchanges a product of composites with a
composite of products by the inverse exchange of the product. Its laws where cells of both
factors occur follow from those of the exchange and of the comparisons of the actions.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.interchange_assoc_left`,
  `BraidedDualizability.BrTensModel.CentredPairing.interchange_assoc_middle`,
  `BraidedDualizability.BrTensModel.CentredPairing.interchange_assoc_right`: associativity against
  the three actions;
* `BraidedDualizability.BrTensModel.CentredPairing.interchange_inv_assoc`,
  `BraidedDualizability.BrTensModel.CentredPairing.interchange_inv_lu`,
  `BraidedDualizability.BrTensModel.CentredPairing.interchange_inv_ru`: the constraints along the
  preorder.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredPairing

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃] {X : CentredCollage k Q A₁ A₂}
  {Y : CentredCollage k Q A₂ A₃} {Z : CentredCollage k Q A₁ A₃} (T : CentredPairing X Y Z)
  {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- The inverse exchange of the product is natural. -/
theorem interchange_inv_naturality {m₁ m₂ : X.collage.Cell p q g} (f : m₁ ⟶ m₂)
    {m₁' m₂' : X.collage.Cell q r g'} (f' : m₁' ⟶ m₂') {n₁ n₂ : Y.collage.Cell p q g}
    (u : n₁ ⟶ n₂) {n₁' n₂' : Y.collage.Cell q r g'} (u' : n₁' ⟶ n₂') :
    T.prod.map (g.trans g') (X.collage.mulHom g g' f f') (Y.collage.mulHom g g' u u') ≫
        (T.prod.interchange g g' m₂ n₂ m₂' n₂').inv =
      (T.prod.interchange g g' m₁ n₁ m₁' n₁').inv ≫
        Z.collage.mulHom g g' (T.prod.map g f u) (T.prod.map g' f' u') := by
  rw [Iso.comp_inv_eq, Category.assoc, T.prod.interchange_naturality g g' f u f' u',
    Iso.inv_hom_id_assoc]

variable (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) (m' : X.collage.Cell q r g')
  (n' : Y.collage.Cell q r g')

/-- The interchange against the action of `A₁`. -/
theorem interchange_assoc_left (a a' : A₁) :
    T.prod.map (g.trans g') (X.left.leftExchange g g' a a' m m').hom
          (𝟙 (Y.collage.mul g g' n n')) ≫
        (T.prod.interchange g g' _ n _ n').inv ≫
          Z.collage.mulHom g g' (T.outerLeft g a m n).inv (T.outerLeft g' a' m' n').inv =
      (T.outerLeft (g.trans g') (a ⊗ a') _ _).inv ≫
        Z.collage.mulLeft le_rfl (g.trans g') _ (T.prod.interchange g g' m n m' n').inv ≫
          (Z.left.leftExchange g g' a a' (T.prod.obj g m n) (T.prod.obj g' m' n')).hom := by
  rw [← cancel_mono (Z.collage.mulIso g g' (T.outerLeft g a m n) (T.outerLeft g' a' m' n')).hom,
    ← cancel_mono (T.prod.interchange g g' _ n _ n').hom]
  simp only [Category.assoc, Collage.mulIso_hom, Collage.mulHom_comp_assoc, Iso.inv_hom_id,
    Collage.mulHom_id, Category.id_comp, Category.comp_id]
  rw [show (Z.left.leftExchange g g' a a' (T.prod.obj g m n) (T.prod.obj g' m' n')).hom ≫
      Z.collage.mulHom g g' (T.outerLeft g a m n).hom (T.outerLeft g' a' m' n').hom ≫
        (T.prod.interchange g g' _ n _ n').hom = _ from
      T.leftExchange_comparison g g' m n m' n' a a']
  rw [← Z.collage.mulLeft_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulLeft]

/-- The interchange against the action of `A₃`. -/
theorem interchange_assoc_right (e e' : A₃) :
    Z.collage.mulRight (g.trans g') le_rfl (T.prod.interchange g g' m n m' n').inv _ ≫
        (Z.right.rightExchange g g' (T.prod.obj g m n) (T.prod.obj g' m' n') e e').hom ≫
          Z.collage.mulHom g g' (T.outerRight g m n e).hom (T.outerRight g' m' n' e').hom =
      (T.outerRight (g.trans g') _ _ (e ⊗ e')).hom ≫
        T.prod.map (g.trans g') (𝟙 (X.collage.mul g g' m m'))
            (Y.right.rightExchange g g' n n' e e').hom ≫
          (T.prod.interchange g g' m _ m' _).inv := by
  rw [← cancel_mono (T.prod.interchange g g' m _ m' _).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show (Z.right.rightExchange g g' (T.prod.obj g m n) (T.prod.obj g' m' n') e e').hom ≫
      Z.collage.mulHom g g' (T.outerRight g m n e).hom (T.outerRight g' m' n' e').hom ≫
        (T.prod.interchange g g' m _ m' _).hom = _ from
      T.rightExchange_comparison g g' m n m' n' e e']
  rw [← Z.collage.mulRight_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulRight]

/-- The interchange against the balancing. -/
theorem interchange_assoc_middle (b b' : A₂) :
    T.prod.map (g.trans g') (X.right.rightExchange g g' m m' b b').hom
          (𝟙 (Y.collage.mul g g' n n')) ≫
        (T.prod.interchange g g' _ n _ n').inv ≫
          Z.collage.mulHom g g' (T.balance g m b n).hom (T.balance g' m' b' n').hom =
      (T.balance (g.trans g') _ (b ⊗ b') _).hom ≫
        T.prod.map (g.trans g') (𝟙 (X.collage.mul g g' m m'))
            (Y.left.leftExchange g g' b b' n n').hom ≫
          (T.prod.interchange g g' m _ m' _).inv := by
  rw [← cancel_mono (T.prod.interchange g g' m _ m' _).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact T.balance_exchange g g' m n m' n' b b'

variable {s : Q} (g'' : r ≤ s) (m'' : X.collage.Cell r s g'') (n'' : Y.collage.Cell r s g'')

/-- The associators along the preorder commute with the inverse exchange. -/
theorem interchange_inv_assoc :
    (T.prod.interchange (g.trans g') g'' (X.collage.mul g g' m m') (Y.collage.mul g g' n n')
          m'' n'').inv ≫
        Z.collage.mulHom (g.trans g') g'' (T.prod.interchange g g' m n m' n').inv (𝟙 _) ≫
          (Z.collage.assoc g g' g'' (T.prod.obj g m n) (T.prod.obj g' m' n')
            (T.prod.obj g'' m'' n'')).hom =
      T.prod.map ((g.trans g').trans g'') (X.collage.assoc g g' g'' m m' m'').hom
          (Y.collage.assoc g g' g'' n n' n'').hom ≫
        (T.prod.interchange g (g'.trans g'') m n (X.collage.mul g' g'' m' m'')
            (Y.collage.mul g' g'' n' n'')).inv ≫
          Z.collage.mulHom g (g'.trans g'') (𝟙 _)
            (T.prod.interchange g' g'' m' n' m'' n'').inv := by
  rw [Iso.inv_comp_eq,
    ← cancel_epi (Z.collage.mulIso (g.trans g') g'' (T.prod.interchange g g' m n m' n')
      (Iso.refl _)).hom]
  simp only [Collage.mulIso_hom, Iso.refl_hom, Collage.mulHom_comp_assoc, Iso.hom_inv_id,
    Category.id_comp, Collage.mulHom_id]
  rw [Collage.mulHom_id_right,
    reassoc_of% (T.prod.interchange_assoc g g' g'' m n m' n' m'' n''),
    Iso.hom_inv_id_assoc, Collage.mulHom_id_left, ← Z.collage.mulLeft_comp, Iso.hom_inv_id]
  simp [Collage.mulLeft]

/-- The left unitors along the preorder commute with the inverse exchange. -/
theorem interchange_inv_lu :
    (T.prod.interchange le_rfl g (X.collage.unit p) (Y.collage.unit p) m n).inv ≫
        Z.collage.mulHom le_rfl g (T.prod.unitIso p).inv (𝟙 _) ≫
          (Z.collage.lu g (T.prod.obj g m n)).hom =
      T.prod.map g (X.collage.lu g m).hom (Y.collage.lu g n).hom := by
  rw [← T.prod.interchange_lu g m n, Collage.mulHom_id_right, ← Z.collage.mulRight_comp_assoc,
    Iso.inv_hom_id]
  simp [Collage.mulRight]

/-- The right unitors along the preorder commute with the inverse exchange. -/
theorem interchange_inv_ru :
    (T.prod.interchange g le_rfl m n (X.collage.unit q) (Y.collage.unit q)).inv ≫
        Z.collage.mulHom g le_rfl (𝟙 _) (T.prod.unitIso q).inv ≫
          (Z.collage.ru g (T.prod.obj g m n)).hom =
      T.prod.map g (X.collage.ru g m).hom (Y.collage.ru g n).hom := by
  rw [← T.prod.interchange_ru g m n, Collage.mulHom_id_left, ← Z.collage.mulLeft_comp_assoc,
    Iso.inv_hom_id]
  simp [Collage.mulLeft]

end CentredPairing

end BraidedDualizability.BrTensModel

end
