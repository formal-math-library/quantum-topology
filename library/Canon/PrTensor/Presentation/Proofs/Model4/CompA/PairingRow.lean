import Canon.PrTensor.Presentation.Proofs.Model4.CompA.Pairing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairAct
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralFunctor

/-!
# The balanced bifunctor of a pairing

In the target of a pairing of centred collages over `A₁, A₂` and `A₂, A₃`, the product of two
cells is linear over `A₁` in the first, over `A₃` in the second and balanced over `A₂`. The
balancing is the middle comparison moved across the product; it may be moved from either side.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.outerLeft`,
  `BraidedDualizability.BrTensModel.CentredPairing.outerRight`: linearity over the outer
  categories;
* `BraidedDualizability.BrTensModel.CentredPairing.balance`: the balancing over the middle one.

## Main results

* `CentredPairing.outerLeft_assoc`, `CentredPairing.outerLeft_unit` and their mirrors: the outer
  comparisons are coherent;
* `CentredPairing.balance_assoc`, `CentredPairing.balance_unit`: so is the balancing;
* `CentredPairing.outerLeft_balance`, `CentredPairing.outerRight_balance`,
  `CentredPairing.outerLeft_outerRight`: they commute.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

section Act

variable {B B' C : Collage k Q} (Φ : CollageProduct B B' C) {i j l : Q}

/-- The exchange followed by isomorphisms of the factors. -/
def actIso (h : i ≤ j) (h' : j ≤ l) {X : B.Cell i j h} {Y : B'.Cell i j h} {X' : B.Cell j l h'}
    {Y' : B'.Cell j l h'} {U : B.Cell i l (h.trans h')} {V : B'.Cell i l (h.trans h')}
    (f : B.mul h h' X X' ≅ U) (g : B'.mul h h' Y Y' ≅ V) :
    C.mul h h' (Φ.obj h X Y) (Φ.obj h' X' Y') ≅ Φ.obj (h.trans h') U V :=
  Φ.interchange h h' X Y X' Y' ≪≫ Φ.mapIso (h.trans h') f g

/-- A crossing of products before the operation joins the factors. -/
@[reassoc]
theorem pairCross_actHom {p q : Q} (g : p ≤ q) {x : B.Cell p p le_rfl} {y : B'.Cell p p le_rfl}
    {m : B.Cell p q g} {n : B'.Cell p q g} {x' : B.Cell q q le_rfl} {y' : B'.Cell q q le_rfl}
    (s : B.mul le_rfl g x m ⟶ B.mul g le_rfl m x')
    (t : B'.mul le_rfl g y n ⟶ B'.mul g le_rfl n y') {U : B.Cell p q g} {V : B'.Cell p q g}
    (f : B.mul g le_rfl m x' ⟶ U) (f' : B'.mul g le_rfl n y' ⟶ V) :
    pairCross Φ g s t ≫ actHom Φ g le_rfl f f' = actHom Φ le_rfl g (s ≫ f) (t ≫ f') := by
  simp only [pairCross, actHom, Category.assoc, Iso.inv_hom_id_assoc]
  erw [Φ.map_comp]

end Act

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃]
  {X : CentredCollage k Q A₁ A₂} {Y : CentredCollage k Q A₂ A₃} {Z : CentredCollage k Q A₁ A₃}

namespace CentredPairing

variable (T : CentredPairing X Y Z) {p q r : Q}

/-- A product of cells is linear over `A₁` in the first. -/
def outerLeft (g : p ≤ q) (a : A₁) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) :
    Z.collage.mul le_rfl g ((Z.left.obj p).obj a) (T.prod.obj g m n) ≅
      T.prod.obj g (X.collage.mul le_rfl g ((X.left.obj p).obj a) m) n :=
  ((Z.collage.comp le_rfl g).mapIso (T.left p a)).app (T.prod.obj g m n) ≪≫
    actIso T.prod le_rfl g (Iso.refl _) (Y.collage.lu g n)

theorem outerLeft_hom (g : p ≤ q) (a : A₁) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) :
    (T.outerLeft g a m n).hom = Z.collage.mulRight le_rfl g (T.left p a).hom (T.prod.obj g m n) ≫
      actHom T.prod le_rfl g (𝟙 _) (Y.collage.lu g n).hom :=
  rfl

/-- A product of cells is linear over `A₃` in the second. -/
def outerRight (g : p ≤ q) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) (e : A₃) :
    Z.collage.mul g le_rfl (T.prod.obj g m n) ((Z.right.obj q).obj e) ≅
      T.prod.obj g m (Y.collage.mul g le_rfl n ((Y.right.obj q).obj e)) :=
  ((Z.collage.comp g le_rfl).obj (T.prod.obj g m n)).mapIso (T.right q e) ≪≫
    actIso T.prod g le_rfl (X.collage.ru g m) (Iso.refl _)

theorem outerRight_hom (g : p ≤ q) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) (e : A₃) :
    (T.outerRight g m n e).hom = Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (T.right q e).hom ≫
      actHom T.prod g le_rfl (X.collage.ru g m).hom (𝟙 _) :=
  rfl

/-- A product of cells is balanced over `A₂`. -/
def balance (g : p ≤ q) (m : X.collage.Cell p q g) (b : A₂) (n : Y.collage.Cell p q g) :
    T.prod.obj g (X.collage.mul g le_rfl m ((X.right.obj q).obj b)) n ≅
      T.prod.obj g m (Y.collage.mul le_rfl g ((Y.left.obj p).obj b) n) :=
  (actIso T.prod g le_rfl (Iso.refl _) (Y.collage.ru g n)).symm ≪≫
    ((Z.collage.comp g le_rfl).obj (T.prod.obj g m n)).mapIso (T.middle q b) ≪≫
      actIso T.prod g le_rfl (X.collage.ru g m) (Y.left.cross g b n).symm

/-- The balancing moved in from the right. -/
@[reassoc]
theorem act_balance (g : p ≤ q) (m : X.collage.Cell p q g) (b : A₂) (n : Y.collage.Cell p q g) :
    actHom T.prod g le_rfl (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b)))
        (Y.collage.ru g n).hom ≫ (T.balance g m b n).hom =
      Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (T.middle q b).hom ≫
        actHom T.prod g le_rfl (X.collage.ru g m).hom (Y.left.cross g b n).inv :=
  Iso.hom_inv_id_assoc
    (actIso T.prod g le_rfl (Iso.refl (X.collage.mul g le_rfl m ((X.right.obj q).obj b)))
      (Y.collage.ru g n)) _

/-- The balancing moved in from the left. -/
@[reassoc]
theorem act_balance' (g : p ≤ q) (m : X.collage.Cell p q g) (b : A₂) (n : Y.collage.Cell p q g) :
    actHom T.prod le_rfl g (X.right.cross g b m).hom (Y.collage.lu g n).hom ≫
        (T.balance g m b n).hom =
      Z.collage.mulRight le_rfl g (T.middle p b).hom (T.prod.obj g m n) ≫
        actHom T.prod le_rfl g (X.collage.lu g m).hom (𝟙 _) := by
  have h₁ : pairCross T.prod g (X.right.cross g b m).hom (unitCross Y.collage g n) ≫
      actHom T.prod g le_rfl (𝟙 _) (Y.collage.ru g n).hom =
        actHom T.prod le_rfl g (X.right.cross g b m).hom (Y.collage.lu g n).hom := by
    rw [pairCross_actHom]
    exact actHom_congr _ _ _ (Category.comp_id _) (by simp [unitCross])
  have h₂ : pairCross T.prod g (unitCross X.collage g m) (Y.left.cross g b n).hom ≫
      actHom T.prod g le_rfl (X.collage.ru g m).hom (Y.left.cross g b n).inv =
        actHom T.prod le_rfl g (X.collage.lu g m).hom (𝟙 _) := by
    rw [pairCross_actHom]
    exact actHom_congr _ _ _ (by simp [unitCross]) (Iso.hom_inv_id _)
  rw [← h₁, ← h₂, Category.assoc]
  erw [T.act_balance]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (T.middle_cross g b m n).symm).trans
    (Category.assoc _ _ _))

/-- The comparison over `A₁` on a composite is that on its first factor. -/
theorem outerLeft_actHom (g : p ≤ q) (g' : q ≤ r) (a : A₁) {m : X.collage.Cell p q g}
    {n : Y.collage.Cell p q g} {m' : X.collage.Cell q r g'} {n' : Y.collage.Cell q r g'}
    {U : X.collage.Cell p r (g.trans g')} {V : Y.collage.Cell p r (g.trans g')}
    (f : X.collage.mul g g' m m' ⟶ U) (f' : Y.collage.mul g g' n n' ⟶ V) :
    Z.collage.mulRight g g' (T.outerLeft g a m n).hom (T.prod.obj g' m' n') ≫
        actHom T.prod g g' ((X.collage.assoc le_rfl g g' _ m m').hom ≫
          X.collage.mulLeft le_rfl (g.trans g') _ f) f' =
      (Z.collage.assoc le_rfl g g' _ _ _).hom ≫
        Z.collage.mulLeft le_rfl (g.trans g') _ (actHom T.prod g g' f f') ≫
          (T.outerLeft (g.trans g') a U V).hom := by
  rw [T.outerLeft_hom, T.outerLeft_hom, Collage.mulRight_comp, Category.assoc]
  erw [actHom_assoc T.prod le_rfl g g' (𝟙 _) (Y.collage.lu g n).hom
    ((X.collage.assoc le_rfl g g' _ m m').hom ≫ X.collage.mulLeft le_rfl (g.trans g') _ f) f'
    f f' (𝟙 _) (Y.collage.lu (g.trans g') V).hom
    (by simp [Collage.mulRight])
    (by rw [Y.collage.lu_naturality, ← Category.assoc, Y.collage.assoc_lu])]
  have e := Z.collage.assoc_naturality_left le_rfl g g' (T.left p a).hom (T.prod.obj g m n)
    (T.prod.obj g' m' n')
  erw [reassoc_of% e, ← reassoc_of% (Z.collage.exchange le_rfl (g.trans g') (T.left p a).hom
    (actHom T.prod g g' f f'))]

/-- The comparison over `A₃` on a composite is that on its second factor. -/
theorem outerRight_actHom (g : p ≤ q) (g' : q ≤ r) (e : A₃) {m : X.collage.Cell p q g}
    {n : Y.collage.Cell p q g} {m' : X.collage.Cell q r g'} {n' : Y.collage.Cell q r g'}
    {U : X.collage.Cell p r (g.trans g')} {V : Y.collage.Cell p r (g.trans g')}
    (f : X.collage.mul g g' m m' ⟶ U) (f' : Y.collage.mul g g' n n' ⟶ V) :
    (Z.collage.assoc g g' le_rfl _ _ _).hom ≫
        Z.collage.mulLeft g g' (T.prod.obj g m n) (T.outerRight g' m' n' e).hom ≫
          actHom T.prod g g' f ((Y.collage.assoc g g' le_rfl n n' _).inv ≫
            Y.collage.mulRight (g.trans g') le_rfl f' _) =
      Z.collage.mulRight (g.trans g') le_rfl (actHom T.prod g g' f f') _ ≫
        (T.outerRight (g.trans g') U V e).hom := by
  rw [T.outerRight_hom, T.outerRight_hom, Collage.mulLeft_comp, Category.assoc]
  erw [← reassoc_of% (Z.collage.exchange (g.trans g') le_rfl (actHom T.prod g g' f f')
    (T.right r e).hom)]
  rw [actHom_assoc T.prod g g' le_rfl f f' (X.collage.ru (g.trans g') U).hom (𝟙 _)
    (X.collage.ru g' m').hom (𝟙 _) f ((Y.collage.assoc g g' le_rfl n n' _).inv ≫
      Y.collage.mulRight (g.trans g') le_rfl f' _)
    (by rw [X.collage.ru_naturality, ← Category.assoc, X.collage.assoc_ru])
    (by simp [Collage.mulLeft])]
  have e' := Z.collage.assoc_naturality_right g g' le_rfl (T.prod.obj g m n)
    (T.prod.obj g' m' n') (T.right r e).hom
  erw [reassoc_of% e']

/-- The comparison over `A₁` is natural. -/
theorem outerLeft_naturality (g : p ≤ q) {a a' : A₁} (f : a ⟶ a') {m m' : X.collage.Cell p q g}
    (u : m ⟶ m') {n n' : Y.collage.Cell p q g} (v : n ⟶ n') :
    Z.collage.mulHom le_rfl g ((Z.left.obj p).map f) (T.prod.map g u v) ≫
        (T.outerLeft g a' m' n').hom =
      (T.outerLeft g a m n).hom ≫
        T.prod.map g (X.collage.mulHom le_rfl g ((X.left.obj p).map f) u) v := by
  rw [T.outerLeft_hom, T.outerLeft_hom, ← Collage.mulHom_id_right, ← Collage.mulHom_id_right,
    Collage.mulHom_comp_assoc, Category.comp_id, T.left_naturality p f, Category.assoc]
  erw [actHom_map]
  rw [← Category.id_comp (T.prod.map g u v), ← Collage.mulHom_comp, Category.assoc,
    mulHom_actHom]
  congr 1
  refine actHom_congr _ _ _ (by simp) ?_
  rw [Collage.mulHom_id_left]
  exact Y.collage.lu_naturality g v

/-- The comparison over `A₃` is natural. -/
theorem outerRight_naturality (g : p ≤ q) {m m' : X.collage.Cell p q g} (u : m ⟶ m')
    {n n' : Y.collage.Cell p q g} (v : n ⟶ n') {e e' : A₃} (f : e ⟶ e') :
    Z.collage.mulHom g le_rfl (T.prod.map g u v) ((Z.right.obj q).map f) ≫
        (T.outerRight g m' n' e').hom =
      (T.outerRight g m n e).hom ≫
        T.prod.map g u (Y.collage.mulHom g le_rfl v ((Y.right.obj q).map f)) := by
  rw [T.outerRight_hom, T.outerRight_hom, ← Collage.mulHom_id_left, ← Collage.mulHom_id_left,
    Collage.mulHom_comp_assoc, Category.comp_id, T.right_naturality q f, Category.assoc]
  erw [actHom_map]
  rw [← Category.id_comp (T.prod.map g u v), ← Collage.mulHom_comp, Category.assoc,
    mulHom_actHom]
  congr 1
  refine actHom_congr _ _ _ ?_ (by simp)
  rw [Collage.mulHom_id_right]
  exact X.collage.ru_naturality g u

/-- The comparison over `A₁` is associative. -/
theorem outerLeft_assoc (g : p ≤ q) (a a' : A₁) (m : X.collage.Cell p q g)
    (n : Y.collage.Cell p q g) :
    Z.collage.mulRight le_rfl g (Z.left.μ p a a').hom (T.prod.obj g m n) ≫
        (T.outerLeft g (a ⊗ a') m n).hom =
      (Z.collage.assoc le_rfl le_rfl g _ _ _).hom ≫
        Z.collage.mulLeft le_rfl g _ (T.outerLeft g a' m n).hom ≫
          (T.outerLeft g a _ n).hom ≫
            T.prod.map g ((X.collage.assoc le_rfl le_rfl g _ _ m).inv ≫
              X.collage.mulRight le_rfl g (X.left.μ p a a').hom m) (𝟙 _) := by
  rw [T.outerLeft_hom, ← Collage.mulRight_comp_assoc, ← T.left_tensor p a a']
  erw [Collage.mulRight_comp]
  change (_ ≫ Z.collage.mulRight le_rfl g
    (actHom T.prod le_rfl le_rfl (X.left.μ p a a').hom _) _) ≫ _ = _
  rw [Category.assoc]
  erw [actHom_assoc T.prod le_rfl le_rfl g (X.left.μ p a a').hom
    (Y.collage.lu le_rfl (Y.collage.unit p)).hom (𝟙 _) (Y.collage.lu g n).hom (𝟙 _)
    (Y.collage.lu g n).hom ((X.collage.assoc le_rfl le_rfl g _ _ m).inv ≫
      X.collage.mulRight le_rfl g (X.left.μ p a a').hom m) (Y.collage.lu g n).hom
    (by simp [Collage.mulLeft])
    (by
      have hu : (Y.collage.lu le_rfl (Y.collage.unit p)).hom =
          (Y.collage.ru le_rfl (Y.collage.unit p)).hom :=
        letI := Y.collage.monoidal p
        MonoidalCategory.unitors_equal
      rw [← Category.assoc, hu]
      exact congrArg (· ≫ _) (Y.collage.triangle le_rfl g (Y.collage.unit p) n).symm)]
  have e := Z.collage.assoc_naturality le_rfl le_rfl g (T.left p a).hom (T.left p a').hom
    (𝟙 (T.prod.obj g m n))
  rw [Collage.mulHom_id_right, Collage.mulHom_id_right] at e
  erw [reassoc_of% e]
  congr 1
  rw [T.outerLeft_hom, T.outerLeft_hom, Collage.mulLeft_comp]
  simp only [Category.assoc]
  erw [actHom_map, reassoc_of% (Z.collage.exchange le_rfl g (T.left p a).hom
    (actHom T.prod le_rfl g (𝟙 _) (Y.collage.lu g n).hom))]
  simp only [Collage.mulHom, Category.assoc]
  erw [reassoc_of% (Z.collage.exchange le_rfl g (T.left p a).hom
    (Z.collage.mulRight le_rfl g (T.left p a').hom (T.prod.obj g m n)))]
  congr 3
  exact actHom_congr _ _ _ (Category.id_comp _).symm (Category.comp_id _).symm

/-- The comparison over `A₁` is unital. -/
theorem outerLeft_unit (g : p ≤ q) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) :
    Z.collage.mulRight le_rfl g (Z.left.ε p).hom (T.prod.obj g m n) ≫
        (T.outerLeft g (𝟙_ A₁) m n).hom =
      (Z.collage.lu g (T.prod.obj g m n)).hom ≫
        T.prod.map g ((X.collage.lu g m).inv ≫
          X.collage.mulRight le_rfl g (X.left.ε p).hom m) (𝟙 _) := by
  rw [T.outerLeft_hom, ← Collage.mulRight_comp_assoc, T.left_unit, Collage.mulRight_comp,
    ← actHom_lu T.prod g m n, Category.assoc, Category.assoc, ← Collage.mulHom_id_right _ _ _
      (T.prod.map _ _ _), ← T.prod.map_id]
  congr 1
  erw [actHom_map, mulHom_actHom]
  exact actHom_congr _ _ _ (by simp [Collage.mulHom_id_right]) (by simp)

/-- The comparison over `A₃` is associative. -/
theorem outerRight_assoc (g : p ≤ q) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g)
    (e e' : A₃) :
    Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (Z.right.μ q e e').hom ≫
        (T.outerRight g m n (e ⊗ e')).hom =
      (Z.collage.assoc g le_rfl le_rfl _ _ _).inv ≫
        Z.collage.mulRight g le_rfl (T.outerRight g m n e).hom _ ≫
          (T.outerRight g m _ e').hom ≫
            T.prod.map g (𝟙 _) ((Y.collage.assoc g le_rfl le_rfl n _ _).hom ≫
              Y.collage.mulLeft g le_rfl n (Y.right.μ q e e').hom) := by
  rw [Iso.eq_inv_comp, T.outerRight_hom, ← Collage.mulLeft_comp_assoc, ← T.right_tensor q e e']
  erw [Collage.mulLeft_comp]
  change _ ≫ (_ ≫ Z.collage.mulLeft g le_rfl _
    (actHom T.prod le_rfl le_rfl _ (Y.right.μ q e e').hom)) ≫ _ = _
  rw [Category.assoc]
  have en := Z.collage.assoc_naturality g le_rfl le_rfl (𝟙 (T.prod.obj g m n))
    (T.right q e).hom (T.right q e').hom
  rw [Collage.mulHom_id_left, Collage.mulHom_id_left] at en
  erw [← reassoc_of% en]
  erw [← actHom_assoc T.prod g le_rfl le_rfl (X.collage.ru g m).hom (𝟙 _)
    (X.collage.ru g m).hom ((Y.collage.assoc g le_rfl le_rfl n _ _).hom ≫
      Y.collage.mulLeft g le_rfl n (Y.right.μ q e e').hom)
    (X.collage.lu le_rfl (X.collage.unit q)).hom (Y.right.μ q e e').hom
    (X.collage.ru g m).hom (𝟙 _)
    (by rw [← Category.assoc]; exact congrArg (· ≫ _)
          (X.collage.triangle g le_rfl m (X.collage.unit q)).symm)
    (by simp [Collage.mulRight])]
  rw [T.outerRight_hom, T.outerRight_hom, Collage.mulRight_comp]
  simp only [Category.assoc]
  erw [actHom_map, ← reassoc_of% (Z.collage.exchange g le_rfl
    (actHom T.prod g le_rfl (X.collage.ru g m).hom (𝟙 _)) (T.right q e').hom)]
  simp only [Collage.mulHom, Category.assoc]
  congr 3
  exact actHom_congr _ _ _ (Category.comp_id _).symm (Category.id_comp _).symm

/-- The comparison over `A₃` is unital. -/
theorem outerRight_unit (g : p ≤ q) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) :
    Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (Z.right.ε q).hom ≫
        (T.outerRight g m n (𝟙_ A₃)).hom =
      (Z.collage.ru g (T.prod.obj g m n)).hom ≫
        T.prod.map g (𝟙 _) ((Y.collage.ru g n).inv ≫
          Y.collage.mulLeft g le_rfl n (Y.right.ε q).hom) := by
  rw [T.outerRight_hom, ← Collage.mulLeft_comp_assoc, T.right_unit, Collage.mulLeft_comp,
    ← actHom_ru T.prod g m n, Category.assoc, Category.assoc, ← Collage.mulHom_id_left _ _ _ _
      (T.prod.map _ _ _), ← T.prod.map_id]
  congr 1
  erw [actHom_map, mulHom_actHom]
  exact actHom_congr _ _ _ (by simp) (by simp [Collage.mulHom_id_left])

/-- The balancing is natural. -/
theorem balance_naturality (g : p ≤ q) {m m' : X.collage.Cell p q g} (u : m ⟶ m') {b b' : A₂}
    (f : b ⟶ b') {n n' : Y.collage.Cell p q g} (v : n ⟶ n') :
    T.prod.map g (X.collage.mulHom g le_rfl u ((X.right.obj q).map f)) v ≫
        (T.balance g m' b' n').hom =
      (T.balance g m b n).hom ≫
        T.prod.map g u (Y.collage.mulHom le_rfl g ((Y.left.obj p).map f) v) := by
  have : IsIso (actHom T.prod g le_rfl (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b)))
      (Y.collage.ru g n).hom) :=
    isIso_actHom T.prod g le_rfl (Iso.refl _) (Y.collage.ru g n)
  rw [← cancel_epi (actHom T.prod g le_rfl (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b)))
    (Y.collage.ru g n).hom)]
  have h₁ : actHom T.prod g le_rfl (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b)))
        (Y.collage.ru g n).hom ≫
          T.prod.map g (X.collage.mulHom g le_rfl u ((X.right.obj q).map f)) v =
      Z.collage.mulHom g le_rfl (T.prod.map g u v) (T.prod.map le_rfl ((X.right.obj q).map f)
          (𝟙 _)) ≫ actHom T.prod g le_rfl (𝟙 _) (Y.collage.ru g n').hom := by
    erw [actHom_map, mulHom_actHom]
    refine actHom_congr _ _ _ (by simp) ?_
    rw [Collage.mulHom_id_right]
    exact (Y.collage.ru_naturality g v).symm
  erw [reassoc_of% h₁, T.act_balance, T.act_balance_assoc, actHom_map]
  rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_left, Collage.mulHom_comp_assoc,
    Category.comp_id, T.middle_naturality, ← Category.id_comp (T.prod.map g u v),
    ← Collage.mulHom_comp, Category.assoc, mulHom_actHom]
  congr 1
  refine actHom_congr _ _ _ ?_ ?_
  · rw [Collage.mulHom_id_right]
    exact X.collage.ru_naturality g u
  · rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Collage.mulHom, Collage.mulHom,
      Category.assoc]
    erw [← reassoc_of% (Y.left.cross_naturality_right g b v), ← Y.left.cross_naturality_left,
      ← reassoc_of% (Y.collage.exchange le_rfl g ((Y.left.obj p).map f) v)]

/-- The comparison over `A₁` commutes with the balancing. -/
theorem outerLeft_balance (g : p ≤ q) (a : A₁) (m : X.collage.Cell p q g) (b : A₂)
    (n : Y.collage.Cell p q g) :
    Z.collage.mulLeft le_rfl g ((Z.left.obj p).obj a) (T.balance g m b n).hom ≫
        (T.outerLeft g a m _).hom =
      (T.outerLeft g a _ n).hom ≫
        T.prod.map g (X.collage.assoc le_rfl g le_rfl _ m _).inv (𝟙 n) ≫
          (T.balance g _ b n).hom := by
  have : IsIso (Z.collage.mulLeft le_rfl g ((Z.left.obj p).obj a) (actHom T.prod g le_rfl
      (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b))) (Y.collage.ru g n).hom)) :=
    (((Z.collage.comp le_rfl g).obj _).mapIso (actIso T.prod g le_rfl (Iso.refl _)
      (Y.collage.ru g n))).isIso_hom
  rw [← cancel_epi (Z.collage.mulLeft le_rfl g ((Z.left.obj p).obj a) (actHom T.prod g le_rfl
      (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b))) (Y.collage.ru g n).hom)),
    ← Collage.mulLeft_comp_assoc, T.act_balance, Collage.mulLeft_comp, Category.assoc]
  have e₁ := T.outerLeft_actHom g le_rfl a (X.collage.ru g m).hom (Y.left.cross g b n).inv
  have e₂ := T.outerLeft_actHom g le_rfl a
    (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b))) (Y.collage.ru g n).hom
  rw [← Iso.inv_comp_eq] at e₁ e₂
  erw [← e₁, ← reassoc_of% e₂]
  have en := Z.collage.assoc_naturality_right le_rfl g le_rfl ((Z.left.obj p).obj a)
    (T.prod.obj g m n) (T.middle q b).hom
  have en' : Z.collage.mulLeft le_rfl g ((Z.left.obj p).obj a)
      (Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (T.middle q b).hom) ≫
        (Z.collage.assoc le_rfl g le_rfl _ _ _).inv =
      (Z.collage.assoc le_rfl g le_rfl _ _ _).inv ≫
        Z.collage.mulLeft g le_rfl _ (T.middle q b).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, en, Iso.inv_hom_id_assoc]
  erw [reassoc_of% en']
  congr 1
  erw [actHom_map_assoc, reassoc_of% (Z.collage.exchange g le_rfl (T.outerLeft g a m n).hom
    (T.middle q b).hom)]
  congr 1
  rw [X.collage.assoc_ru]
  rw [← T.act_balance]
  congr 1
  exact actHom_congr _ _ _ (by simp [Collage.mulLeft]) (Category.comp_id _).symm

/-- The comparison over `A₃` commutes with the balancing. -/
theorem outerRight_balance (g : p ≤ q) (m : X.collage.Cell p q g) (b : A₂)
    (n : Y.collage.Cell p q g) (e : A₃) :
    Z.collage.mulRight g le_rfl (T.balance g m b n).hom ((Z.right.obj q).obj e) ≫
        (T.outerRight g m _ e).hom =
      (T.outerRight g _ n e).hom ≫ (T.balance g m b _).hom ≫
        T.prod.map g (𝟙 m) (Y.collage.assoc le_rfl g le_rfl _ n _).inv := by
  have : IsIso (Z.collage.mulRight g le_rfl (actHom T.prod le_rfl g (X.right.cross g b m).hom
      (Y.collage.lu g n).hom) ((Z.right.obj q).obj e)) :=
    (((Z.collage.comp g le_rfl).mapIso (actIso T.prod le_rfl g (X.right.cross g b m)
      (Y.collage.lu g n))).app _).isIso_hom
  rw [← cancel_epi (Z.collage.mulRight g le_rfl (actHom T.prod le_rfl g
      (X.right.cross g b m).hom (Y.collage.lu g n).hom) ((Z.right.obj q).obj e)),
    ← Collage.mulRight_comp_assoc, T.act_balance', Collage.mulRight_comp, Category.assoc]
  erw [← T.outerRight_actHom le_rfl g e (X.collage.lu g m).hom
      (𝟙 (Y.collage.mul le_rfl g ((Y.left.obj p).obj b) n)),
    ← reassoc_of% (T.outerRight_actHom le_rfl g e (X.right.cross g b m).hom
      (Y.collage.lu g n).hom)]
  erw [reassoc_of% (Z.collage.assoc_naturality_left le_rfl g le_rfl (T.middle p b).hom
    (T.prod.obj g m n) ((Z.right.obj q).obj e))]
  congr 1
  erw [← reassoc_of% (Z.collage.exchange le_rfl g (T.middle p b).hom
    (T.outerRight g m n e).hom)]
  congr 1
  rw [← Y.collage.assoc_lu g le_rfl, Iso.inv_hom_id_assoc]
  erw [T.act_balance'_assoc, actHom_map]
  congr 1
  refine actHom_congr _ _ _ (Category.comp_id _).symm ?_
  simp [Collage.mulRight]

/-- The two outer comparisons commute. -/
theorem outerLeft_outerRight (g : p ≤ q) (a : A₁) (m : X.collage.Cell p q g)
    (n : Y.collage.Cell p q g) (e : A₃) :
    Z.collage.mulRight g le_rfl (T.outerLeft g a m n).hom ((Z.right.obj q).obj e) ≫
        (T.outerRight g _ n e).hom =
      (Z.collage.assoc le_rfl g le_rfl _ _ _).hom ≫
        Z.collage.mulLeft le_rfl g _ (T.outerRight g m n e).hom ≫
          (T.outerLeft g a m _).hom := by
  rw [T.outerRight_hom, T.outerRight_hom, Collage.mulLeft_comp, Category.assoc]
  erw [← reassoc_of% (Z.collage.exchange g le_rfl (T.outerLeft g a m n).hom (T.right q e).hom)]
  have h : Z.collage.mulRight g le_rfl (T.outerLeft g a m n).hom
        (T.prod.obj le_rfl (X.collage.unit q) ((Y.right.obj q).obj e)) ≫
        actHom T.prod g le_rfl (X.collage.ru g _).hom (𝟙 _) =
      (Z.collage.assoc le_rfl g le_rfl _ _ _).hom ≫
        Z.collage.mulLeft le_rfl g _ (actHom T.prod g le_rfl (X.collage.ru g m).hom (𝟙 _)) ≫
          (T.outerLeft g a m (Y.collage.mul g le_rfl n ((Y.right.obj q).obj e))).hom := by
    have e₁ := T.outerLeft_actHom g le_rfl a (n := n) (X.collage.ru g m).hom
      (𝟙 (Y.collage.mul g le_rfl n ((Y.right.obj q).obj e)))
    rw [X.collage.assoc_ru] at e₁
    exact e₁
  erw [h, reassoc_of% (Z.collage.assoc_naturality_right le_rfl g le_rfl
    ((Z.left.obj p).obj a) (T.prod.obj g m n) (T.right q e).hom)]

/-- The balancing over the unit is trivial. -/
theorem balance_unit (g : p ≤ q) (m : X.collage.Cell p q g) (n : Y.collage.Cell p q g) :
    T.prod.map g ((X.collage.ru g m).inv ≫
        X.collage.mulLeft g le_rfl m (X.right.ε q).hom) (𝟙 n) ≫
          (T.balance g m (𝟙_ A₂) n).hom =
      T.prod.map g (𝟙 m) ((Y.collage.lu g n).inv ≫
        Y.collage.mulRight le_rfl g (Y.left.ε p).hom n) := by
  rw [← cancel_epi (Z.collage.ru g (T.prod.obj g m n)).hom, ← actHom_ru T.prod g m n]
  simp only [Category.assoc]
  congr 1
  have h₁ : actHom T.prod g le_rfl (X.collage.ru g m).hom (Y.collage.ru g n).hom ≫
        T.prod.map g ((X.collage.ru g m).inv ≫
          X.collage.mulLeft g le_rfl m (X.right.ε q).hom) (𝟙 n) =
      Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (T.prod.map le_rfl (X.right.ε q).hom (𝟙 _)) ≫
        actHom T.prod g le_rfl (𝟙 _) (Y.collage.ru g n).hom := by
    rw [← Collage.mulHom_id_left _ _ _ _ (T.prod.map _ _ _), ← T.prod.map_id, mulHom_actHom]
    erw [actHom_map]
    exact actHom_congr _ _ _ (by simp [Collage.mulHom_id_left]) (by simp)
  erw [reassoc_of% h₁, T.act_balance, ← Collage.mulLeft_comp_assoc, T.middle_unit,
    ← Collage.mulHom_id_left, ← T.prod.map_id, mulHom_actHom, actHom_map]
  refine actHom_congr _ _ _ ?_ ?_
  · simp
  · rw [Collage.mulHom_id_left, Iso.comp_inv_eq, Category.assoc, Category.assoc]
    erw [Y.left.cross_tensorUnit g n]
    simp

/-- The balancing is associative. -/
theorem balance_assoc (g : p ≤ q) (m : X.collage.Cell p q g) (b b' : A₂)
    (n : Y.collage.Cell p q g) :
    T.prod.map g ((X.collage.assoc g le_rfl le_rfl m _ _).hom ≫
          X.collage.mulLeft g le_rfl m (X.right.μ q b b').hom) (𝟙 n) ≫
        (T.balance g m (b ⊗ b') n).hom =
      (T.balance g _ b' n).hom ≫ (T.balance g m b _).hom ≫
        T.prod.map g (𝟙 m) ((Y.collage.assoc le_rfl le_rfl g _ _ n).inv ≫
          Y.collage.mulRight le_rfl g (Y.left.μ p b b').hom n) := by
  let c₀ : Z.collage.mul le_rfl g (T.prod.obj le_rfl ((X.right.obj p).obj b) (Y.collage.unit p))
      (T.prod.obj g m n) ⟶ T.prod.obj g (X.collage.mul g le_rfl m ((X.right.obj q).obj b)) n :=
    actHom T.prod le_rfl g (X.right.cross g b m).hom (Y.collage.lu g n).hom
  let w : Z.collage.mul g le_rfl (Z.collage.mul le_rfl g
      (T.prod.obj le_rfl ((X.right.obj p).obj b) (Y.collage.unit p)) (T.prod.obj g m n))
      (T.prod.obj le_rfl ((X.right.obj q).obj b') (Y.collage.unit q)) ≅
        T.prod.obj g (X.collage.mul g le_rfl (X.collage.mul g le_rfl m ((X.right.obj q).obj b))
          ((X.right.obj q).obj b')) n :=
    ((Z.collage.comp g le_rfl).mapIso (actIso T.prod le_rfl g (X.right.cross g b m)
      (Y.collage.lu g n))).app _ ≪≫
      actIso T.prod g le_rfl (Iso.refl _) (Y.collage.ru g n)
  have hw : w.hom = Z.collage.mulRight g le_rfl c₀ _ ≫
      actHom T.prod g le_rfl (𝟙 _) (Y.collage.ru g n).hom := rfl
  rw [← cancel_epi w.hom, hw]
  have hL : actHom T.prod g le_rfl (𝟙 (X.collage.mul g le_rfl
        (X.collage.mul g le_rfl m ((X.right.obj q).obj b)) ((X.right.obj q).obj b')))
        (Y.collage.ru g n).hom ≫
        T.prod.map g ((X.collage.assoc g le_rfl le_rfl m _ _).hom ≫
          X.collage.mulLeft g le_rfl m (X.right.μ q b b').hom) (𝟙 n) =
      actHom T.prod g le_rfl ((X.collage.assoc g le_rfl le_rfl m _ _).hom ≫
        X.collage.mulLeft g le_rfl m (X.right.μ q b b').hom) (Y.collage.ru g n).hom := by
    erw [actHom_map]
    exact actHom_congr _ _ _ (Category.id_comp _) (Category.comp_id _)
  have hc : c₀ = pairCross T.prod g (X.right.cross g b m).hom (unitCross Y.collage g n) ≫
      actHom T.prod g le_rfl (𝟙 _) (Y.collage.ru g n).hom := by
    rw [pairCross_actHom]
    exact actHom_congr _ _ _ (Category.comp_id _).symm (by simp [unitCross])
  have a₁ := actHom_assoc T.prod g le_rfl le_rfl
    (𝟙 (X.collage.mul g le_rfl m ((X.right.obj q).obj b))) (Y.collage.ru g n).hom
    ((X.collage.assoc g le_rfl le_rfl m _ _).hom ≫
        X.collage.mulLeft g le_rfl m (X.right.μ q b b').hom) (Y.collage.ru g n).hom
    (X.right.μ q b b').hom (Y.collage.lu le_rfl (Y.collage.unit q)).hom (𝟙 _)
    (Y.collage.ru g n).hom (by simp [Collage.mulRight])
    (by rw [← Category.assoc]; exact congrArg (· ≫ _)
          (Y.collage.triangle g le_rfl n (Y.collage.unit q)).symm)
  calc
    _ = Z.collage.mulRight g le_rfl
          (pairCross T.prod g (X.right.cross g b m).hom (unitCross Y.collage g n)) _ ≫
        (Z.collage.assoc g le_rfl le_rfl _ _ _).hom ≫
          Z.collage.mulLeft g le_rfl _ (Z.collage.mulHom le_rfl le_rfl (T.middle q b).hom
            (T.middle q b').hom ≫ actHom T.prod le_rfl le_rfl
              (X.collage.lu le_rfl (X.collage.unit q)).hom (Y.left.μ q b b').hom) ≫
            actHom T.prod g le_rfl (X.collage.ru g m).hom
              (Y.left.cross g (b ⊗ b') n).inv := by
      simp only [Category.assoc]
      erw [reassoc_of% hL, hc, Collage.mulRight_comp, Category.assoc, reassoc_of% a₁,
        T.act_balance, T.middle_tensor q b b', ← Collage.mulLeft_comp_assoc]
      simp only [actHom, Category.assoc]
    _ = Z.collage.mulHom g le_rfl
          (Z.collage.mulRight le_rfl g (T.middle p b).hom (T.prod.obj g m n))
          (T.middle q b').hom ≫
        Z.collage.mulRight g le_rfl
          (actHom T.prod le_rfl g (X.collage.lu g m).hom (Y.left.cross g b n).hom) _ ≫
          actHom T.prod g le_rfl (X.collage.ru g m).hom
            ((Y.collage.assoc g le_rfl le_rfl n _ _).hom ≫
              Y.collage.mulLeft g le_rfl n (Y.left.μ q b b').hom ≫
                (Y.left.cross g (b ⊗ b') n).inv) := by
      have a₂ := actHom_assoc T.prod g le_rfl le_rfl (X.collage.ru g m).hom
        (𝟙 (Y.collage.mul g le_rfl n ((Y.left.obj q).obj b)))
        (X.collage.ru g m).hom ((Y.collage.assoc g le_rfl le_rfl n _ _).hom ≫
          Y.collage.mulLeft g le_rfl n (Y.left.μ q b b').hom ≫
            (Y.left.cross g (b ⊗ b') n).inv)
        (X.collage.lu le_rfl (X.collage.unit q)).hom (Y.left.μ q b b').hom
        (X.collage.ru g m).hom (Y.left.cross g (b ⊗ b') n).inv
        (by rw [← Category.assoc]; exact congrArg (· ≫ _)
              (X.collage.triangle g le_rfl m (X.collage.unit q)).symm)
        (by simp [Collage.mulRight])
      have en := Z.collage.assoc_naturality g le_rfl le_rfl (𝟙 (T.prod.obj g m n))
        (T.middle q b).hom (T.middle q b').hom
      rw [Collage.mulHom_id_left, Collage.mulHom_id_left] at en
      have hp : pairCross T.prod g (unitCross X.collage g m) (Y.left.cross g b n).hom ≫
          actHom T.prod g le_rfl (X.collage.ru g m).hom (𝟙 _) =
            actHom T.prod le_rfl g (X.collage.lu g m).hom (Y.left.cross g b n).hom := by
        rw [pairCross_actHom]
        exact actHom_congr _ _ _ (by simp [unitCross]) (Category.comp_id _)
      rw [Collage.mulLeft_comp, Category.assoc]
      erw [← reassoc_of% en, ← a₂, ← hp]
      rw [Collage.mulRight_comp, Category.assoc, ← Collage.mulHom_id_right,
        ← Collage.mulHom_id_right _ _ _ (pairCross _ _ _ _)]
      erw [Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, T.middle_cross g b m n]
      rw [Category.id_comp, Category.comp_id]
    _ = Z.collage.mulHom g le_rfl
          (Z.collage.mulRight le_rfl g (T.middle p b).hom (T.prod.obj g m n))
          (T.middle q b').hom ≫
        (Z.collage.assoc le_rfl g le_rfl _ _ _).hom ≫
          Z.collage.mulLeft le_rfl g _
            (actHom T.prod g le_rfl (X.collage.ru g m).hom (Y.left.cross g b' n).inv) ≫
          actHom T.prod le_rfl g (X.collage.lu g m).hom
            ((Y.collage.assoc le_rfl le_rfl g _ _ n).inv ≫
              Y.collage.mulRight le_rfl g (Y.left.μ p b b').hom n) := by
      congr 1
      exact actHom_assoc T.prod le_rfl g le_rfl _ _ _ _ _ _ _ _
        (by rw [X.collage.ru_naturality, ← Category.assoc, X.collage.assoc_ru])
        (by
          have t := Y.left.cross_tensor g b b' n
          rw [← Category.assoc _ (Y.collage.mulLeft g le_rfl n (Y.left.μ q b b').hom),
            ← Category.assoc, Iso.comp_inv_eq]
          simp only [Category.assoc]
          erw [t]
          simp [Collage.mulLeft, ← Functor.map_comp_assoc])
    _ = _ := by
      have a₃ := actHom_assoc T.prod le_rfl g le_rfl (X.right.cross g b m).hom
        (Y.collage.lu g n).hom (X.collage.ru g _).hom (Y.left.cross g b' n).inv
        (X.collage.ru g m).hom (Y.left.cross g b' n).inv (X.right.cross g b m).hom
        (Y.collage.lu g _).hom
        (by rw [X.collage.ru_naturality, ← Category.assoc, X.collage.assoc_ru])
        (by rw [Y.collage.lu_naturality, ← Category.assoc, Y.collage.assoc_lu])
      simp only [Category.assoc]
      erw [T.act_balance_assoc, ← reassoc_of% (Z.collage.exchange g le_rfl c₀
        (T.middle q b').hom)]
      erw [reassoc_of% a₃, T.act_balance'_assoc, actHom_map,
        reassoc_of% (Z.collage.exchange le_rfl g (T.middle p b).hom
          (actHom T.prod g le_rfl (X.collage.ru g m).hom (Y.left.cross g b' n).inv)),
        ← reassoc_of% (Z.collage.assoc_naturality_left le_rfl g le_rfl (T.middle p b).hom
          (T.prod.obj g m n) (T.prod.obj le_rfl (X.collage.unit q) ((Y.left.obj q).obj b'))),
        reassoc_of% (Z.collage.exchange g le_rfl
          (Z.collage.mulRight le_rfl g (T.middle p b).hom (T.prod.obj g m n)) (T.middle q b').hom)]
      simp only [Collage.mulHom, Category.assoc]
      congr 4
      exact actHom_congr _ _ _ (Category.comp_id _).symm (Category.id_comp _).symm

end CentredPairing

end BraidedDualizability.BrTensModel

end
