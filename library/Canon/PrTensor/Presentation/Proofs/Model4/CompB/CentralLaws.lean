import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.ExchangeLaws
import Canon.PrTensor.Presentation.Proofs.Model4.Product.MidSwap

/-!
# Laws of the exchanges of central systems

The exchanges of a central system are associative against tensor products of the acting objects
and against composition of the cells, and the exchanges of the two systems of a centred collage
commute. These are the coherence of the interchange of the plane of a centred collage.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_assoc`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_assoc`,
  `BraidedDualizability.BrTensModel.CentredCollage.exchange_assoc`: associativity against the
  acting direction.
* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_regroup`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_regroup`: compatibility with
  regrouping of cells.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- An isomorphism of cells as one of the bicategory of the collage. -/
abbrev arrowIso {B : Collage k Q} {p q : Q} {g : p ≤ q} {X Y : B.Cell p q g} (e : X ≅ Y) :
    cellArrow X ≅ cellArrow Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The image of an exchange under a monoidal functor, as a composite with the constraints. -/
theorem map_midSwap_eq {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (x : C) {z c c' z' : C} (g : z ⊗ c ⟶ c' ⊗ z')
    (w : C) :
    F.map (midSwap x g w) = δ F (x ⊗ z) (c ⊗ w) ≫ δ F x z ▷ F.obj (c ⊗ w) ≫
      (F.obj x ⊗ F.obj z) ◁ δ F c w ≫
        midSwap (F.obj x) (μ F z c ≫ F.map g ≫ δ F c' z') (F.obj w) ≫
          (μ F x c' ▷ (F.obj z' ⊗ F.obj w) ≫ F.obj (x ⊗ c') ◁ μ F z' w) ≫
            μ F (x ⊗ c') (z' ⊗ w) := by
  rw [← tensorHom_def (μ F x c') (μ F z' w), ← μ_map_midSwap, tensorHom_def]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc (μ F x z) (δ F c w), ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

namespace CentralSystem

open MonoidalCategory

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {B : Collage k Q} (S : CentralSystem B A br) {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s)

/-- A tensor constraint as an isomorphism of the bicategory of the collage. -/
abbrev μArrow (q : Q) (a b : A) :
    cellArrow ((S.obj q).obj a) ≫ cellArrow ((S.obj q).obj b) ≅
      cellArrow ((S.obj q).obj (a ⊗ b)) :=
  arrowIso (S.μ q a b)

/-- The crossing of a composite of cells, inverted. -/
theorem cross_comp_inv (a : A) (X : B.Cell p q g) (Y : B.Cell q r g') :
    (S.cross (g.trans g') a (B.mul g g' X Y)).inv =
      (B.assoc g g' le_rfl X Y ((S.obj r).obj a)).hom ≫ B.mulLeft g g' X (S.cross g' a Y).inv ≫
        (B.assoc g le_rfl g' X ((S.obj q).obj a) Y).inv ≫ B.mulRight g g' (S.cross g a X).inv Y ≫
          (B.assoc le_rfl g g' ((S.obj p).obj a) X Y).hom := by
  let c := (B.assoc le_rfl g g' ((S.obj p).obj a) X Y).symm ≪≫
    B.mulIso (le_rfl.trans g) g' (S.cross g a X) (Iso.refl Y) ≪≫
      B.assoc g le_rfl g' X ((S.obj q).obj a) Y ≪≫
        B.mulIso g (le_rfl.trans g') (Iso.refl X) (S.cross g' a Y) ≪≫
          (B.assoc g g' le_rfl X Y ((S.obj r).obj a)).symm
  have h : S.cross (g.trans g') a (B.mul g g' X Y) = c := Iso.ext (by
    simp [c, S.cross_comp g g' a X Y, Collage.mulIso_hom, Collage.mulHom_id_right,
      Collage.mulHom_id_left])
  rw [h]
  simp [c, Collage.mulIso, Collage.mulHom_id_right, Collage.mulHom_id_left]

/-- The crossing of a tensor product, inverted. -/
theorem cross_tensor_inv (a a' : A) (X : B.Cell p q g) :
    B.mulLeft g le_rfl X (S.μ q a a').hom ≫ (S.cross g (a ⊗ a') X).inv =
      ((B.assoc g le_rfl le_rfl X ((S.obj q).obj a) ((S.obj q).obj a')).inv ≫
        B.mulRight g le_rfl (S.cross g a X).inv ((S.obj q).obj a') ≫
          (B.assoc le_rfl g le_rfl ((S.obj p).obj a) X ((S.obj q).obj a')).hom ≫
            B.mulLeft le_rfl g ((S.obj p).obj a) (S.cross g a' X).inv ≫
              (B.assoc le_rfl le_rfl g ((S.obj p).obj a) ((S.obj p).obj a') X).inv) ≫
        B.mulRight le_rfl g (S.μ p a a').hom X := by
  let c := B.assoc le_rfl le_rfl g ((S.obj p).obj a) ((S.obj p).obj a') X ≪≫
    B.mulIso le_rfl (le_rfl.trans g) (Iso.refl _) (S.cross g a' X) ≪≫
      (B.assoc le_rfl g le_rfl ((S.obj p).obj a) X ((S.obj q).obj a')).symm ≪≫
        B.mulIso (le_rfl.trans g) le_rfl (S.cross g a X) (Iso.refl _) ≪≫
          B.assoc g le_rfl le_rfl X ((S.obj q).obj a) ((S.obj q).obj a')
  have hc : c ≪≫ B.mulIso g le_rfl (Iso.refl X) (S.μ q a a') =
      B.mulIso le_rfl g (S.μ p a a') (Iso.refl X) ≪≫ S.cross g (a ⊗ a') X := Iso.ext (by
    simp [c, S.cross_tensor g a a' X, Collage.mulIso_hom, Collage.mulHom_id_right,
      Collage.mulHom_id_left])
  have h : c.inv ≫ B.mulRight le_rfl g (S.μ p a a').hom X =
      B.mulLeft g le_rfl X (S.μ q a a').hom ≫ (S.cross g (a ⊗ a') X).inv := by
    have e := congrArg Iso.hom hc
    simp only [Iso.trans_hom, Collage.mulIso_hom, Iso.refl_hom, Collage.mulHom_id_right,
      Collage.mulHom_id_left] at e
    rw [Iso.inv_comp_eq, reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  rw [← h]
  simp [c, Collage.mulIso, Collage.mulHom_id_right, Collage.mulHom_id_left]

open Bicategory in
/-- The functor at a point carries an exchange of middle factors to an exchange. -/
theorem map_midSwap (x : A) {y x' : A} (c : y ⊗ x' ⟶ x' ⊗ y) (y' : A)
    (γ : B.mul le_rfl le_rfl ((S.obj q).obj y) ((S.obj q).obj x') ⟶
      B.mul le_rfl le_rfl ((S.obj q).obj x') ((S.obj q).obj y))
    (h : γ ≫ (S.μ q x' y).hom = (S.μ q y x').hom ≫ (S.obj q).map c) :
    (S.obj q).map (midSwap x c y') =
      (S.μ q (x ⊗ y) (x' ⊗ y')).inv ≫
        B.mulRight le_rfl le_rfl (S.μ q x y).inv ((S.obj q).obj (x' ⊗ y')) ≫
          B.mulLeft le_rfl le_rfl _ (S.μ q x' y').inv ≫
            middleExchange (B := CollagePoints B) (cellArrow ((S.obj q).obj x))
              (g := cellArrow ((S.obj q).obj y)) (h := cellArrow ((S.obj q).obj x'))
              (g' := cellArrow ((S.obj q).obj x')) (h' := cellArrow ((S.obj q).obj y)) γ
              (cellArrow ((S.obj q).obj y')) ≫
              (B.mulRight le_rfl le_rfl (S.μ q x x').hom _ ≫
                B.mulLeft le_rfl le_rfl _ (S.μ q y y').hom) ≫
              (S.μ q (x ⊗ x') (y ⊗ y')).hom := by
  let := B.monoidal q
  let := S.objMonoidal q
  have hγ : Functor.LaxMonoidal.μ (S.obj q) y x' ≫ (S.obj q).map c ≫
      Functor.OplaxMonoidal.δ (S.obj q) x' y = γ := by
    change (S.μ q y x').hom ≫ _ ≫ (S.μ q x' y).inv = γ
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  have e := map_midSwap_eq (S.obj q) x c y'
  rw [hγ] at e
  exact e

/-- The exchange on the left is a middle exchange of the bicategory of the collage. -/
theorem leftExchange_hom (a b : A) (X : B.Cell p q g) (Y : B.Cell q r g') :
    (S.leftExchange g g' a b X Y).hom =
      leftMiddle (B := CollagePoints B) (u := cellArrow ((S.obj p).obj a))
        (v := cellArrow ((S.obj p).obj b)) (Z := cellArrow ((S.obj p).obj (a ⊗ b)))
        (S.μArrow p a b) (m := cellArrow X) (w := cellArrow ((S.obj q).obj b))
        (S.cross g b X).hom (cellArrow Y) := by
  simp only [leftExchange, Iso.trans_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.refl_hom,
    Collage.mulHom_id_right, middleIso_hom]
  rfl

/-- The exchange on the right is a middle exchange of the bicategory of the collage. -/
theorem rightExchange_hom (X : B.Cell p q g) (Y : B.Cell q r g') (a b : A) :
    (S.rightExchange g g' X Y a b).hom =
      rightMiddle (B := CollagePoints B) (z := cellArrow ((S.obj r).obj a))
        (t := cellArrow ((S.obj r).obj b)) (Z := cellArrow ((S.obj r).obj (a ⊗ b)))
        (S.μArrow r a b) (n := cellArrow Y) (y := cellArrow ((S.obj q).obj a))
        (cellArrow X) (S.cross g' a Y).inv := by
  simp only [rightExchange, Iso.trans_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.refl_hom,
    Collage.mulHom_id_left, middleIso_hom]
  rfl

/-- The exchange on the left is associative against tensor products of acting objects. -/
theorem leftExchange_assoc (x y x' y' : A) (X : B.Cell p q g) (Y : B.Cell q r g') :
    B.mulRight le_rfl (g.trans g') ((S.obj p).map (midSwap x (br y x').hom y')) (B.mul g g' X Y) ≫
        (S.leftExchange g g' (x ⊗ x') (y ⊗ y') X Y).hom ≫
          B.mulHom g g'
            (B.mulRight le_rfl g (S.μ p x x').inv X ≫
              (B.assoc le_rfl le_rfl g ((S.obj p).obj x) ((S.obj p).obj x') X).hom)
            (B.mulRight le_rfl g' (S.μ q y y').inv Y ≫
              (B.assoc le_rfl le_rfl g' ((S.obj q).obj y) ((S.obj q).obj y') Y).hom) =
      (B.mulRight le_rfl (g.trans g') (S.μ p (x ⊗ y) (x' ⊗ y')).inv _ ≫
          (B.assoc le_rfl le_rfl (g.trans g') ((S.obj p).obj (x ⊗ y))
            ((S.obj p).obj (x' ⊗ y')) (B.mul g g' X Y)).hom) ≫
        B.mulLeft le_rfl (g.trans g') ((S.obj p).obj (x ⊗ y)) (S.leftExchange g g' x' y' X Y).hom ≫
          (S.leftExchange g g' x y (B.mul le_rfl g ((S.obj p).obj x') X)
            (B.mul le_rfl g' ((S.obj q).obj y') Y)).hom := by
  rw [S.leftExchange_hom, S.leftExchange_hom, S.leftExchange_hom, S.cross_comp le_rfl g]
  exact leftMiddle_assoc (B := CollagePoints B) (m := cellArrow X) (n := cellArrow Y)
    (S.μArrow p x x') (S.μArrow p y y')
    (S.μArrow p x y) (S.μArrow p x' y') (S.μArrow p (x ⊗ y) (x' ⊗ y'))
    (S.μArrow p (x ⊗ x') (y ⊗ y')) (S.μArrow q y y')
    ((S.obj p).map (midSwap x (br y x').hom y')) (S.cross le_rfl y ((S.obj p).obj x')).hom
    (S.cross g y X).hom (S.cross g y' X).hom (S.cross g (y ⊗ y') X).hom
    (S.map_midSwap x _ y' _ (S.cross_braiding p y x'))
    (by
      refine (S.cross_tensor g y y' X).trans ?_
      simp only [Category.assoc]
      rfl)

/-- The exchange on the right is associative against tensor products of acting objects. -/
theorem rightExchange_assoc (X : B.Cell p q g) (Y : B.Cell q r g') (x y x' y' : A) :
    B.mulRight (g.trans g') le_rfl (S.rightExchange g g' X Y x y).hom ((S.obj r).obj (x' ⊗ y')) ≫
        (S.rightExchange g g' (B.mul g le_rfl X ((S.obj q).obj x))
          (B.mul g' le_rfl Y ((S.obj r).obj y)) x' y').hom ≫
          B.mulHom g g'
            ((B.assoc g le_rfl le_rfl X ((S.obj q).obj x) ((S.obj q).obj x')).hom ≫
              B.mulLeft g le_rfl X (S.μ q x x').hom)
            ((B.assoc g' le_rfl le_rfl Y ((S.obj r).obj y) ((S.obj r).obj y')).hom ≫
              B.mulLeft g' le_rfl Y (S.μ r y y').hom) =
      ((B.assoc (g.trans g') le_rfl le_rfl (B.mul g g' X Y) ((S.obj r).obj (x ⊗ y))
          ((S.obj r).obj (x' ⊗ y'))).hom ≫
          B.mulLeft (g.trans g') le_rfl _ (S.μ r (x ⊗ y) (x' ⊗ y')).hom) ≫
        B.mulLeft (g.trans g') le_rfl (B.mul g g' X Y)
            ((S.obj r).map (midSwap x (br x' y).inv y')) ≫
          (S.rightExchange g g' X Y (x ⊗ x') (y ⊗ y')).hom := by
  rw [S.rightExchange_hom, S.rightExchange_hom, S.rightExchange_hom, S.cross_comp_inv g' le_rfl]
  exact rightMiddle_assoc (B := CollagePoints B) (m := cellArrow X) (n := cellArrow Y)
    (S.μArrow r x x') (S.μArrow r y y')
    (S.μArrow r x y) (S.μArrow r x' y') (S.μArrow r (x ⊗ y) (x' ⊗ y'))
    (S.μArrow r (x ⊗ x') (y ⊗ y')) (S.μArrow q x x')
    ((S.obj r).map (midSwap x (br x' y).inv y')) (S.cross le_rfl x' ((S.obj r).obj y)).inv
    (S.cross g' x Y).inv (S.cross g' x' Y).inv (S.cross g' (x ⊗ x') Y).inv
    (S.map_midSwap x _ y' _ (by
      rw [Iso.inv_comp_eq, reassoc_of% (S.cross_braiding r x' y), ← (S.obj r).map_comp,
        Iso.hom_inv_id]
      simp))
    (S.cross_tensor_inv g' x x' Y)

/-- The exchange on the left commutes with regrouping of cells. -/
theorem leftExchange_regroup (x y z : A) (X : B.Cell p q g) (Y : B.Cell q r g')
    (Z : B.Cell r s g'') :
    (S.leftExchange (g.trans g') g'' (x ⊗ y) z (B.mul g g' X Y) Z).hom ≫
        B.mulRight (g.trans g') g'' (S.leftExchange g g' x y X Y).hom
            (B.mul le_rfl g'' ((S.obj r).obj z) Z) ≫
          (B.assoc g g' g'' (B.mul le_rfl g ((S.obj p).obj x) X)
            (B.mul le_rfl g' ((S.obj q).obj y) Y) (B.mul le_rfl g'' ((S.obj r).obj z) Z)).hom =
      (B.mulRight le_rfl ((g.trans g').trans g'') ((S.obj p).map (α_ x y z).hom) _ ≫
          B.mulLeft le_rfl ((g.trans g').trans g'') _ (B.assoc g g' g'' X Y Z).hom) ≫
        (S.leftExchange g (g'.trans g'') x (y ⊗ z) X (B.mul g' g'' Y Z)).hom ≫
          B.mulLeft g (g'.trans g'') _ (S.leftExchange g' g'' y z Y Z).hom := by
  rw [S.leftExchange_hom, S.leftExchange_hom, S.leftExchange_hom, S.leftExchange_hom,
    S.cross_comp g g']
  exact leftMiddle_regroup (B := CollagePoints B) (m₁ := cellArrow X) (m₂ := cellArrow Y)
    (m₃ := cellArrow Z) (w₃' := cellArrow ((S.obj r).obj z)) (S.μArrow p x y) (S.μArrow p y z)
    (S.μArrow p (x ⊗ y) z) (S.μArrow p x (y ⊗ z)) (S.μArrow q y z)
    ((S.obj p).map (α_ x y z).hom) (S.cross g y X).hom (S.cross g z X).hom (S.cross g' z Y).hom
    (S.cross g (y ⊗ z) X).hom
    (by
      have e := S.μ_assoc p x y z
      change _ = (S.μ p (x ⊗ y) z).inv ≫ B.mulRight le_rfl le_rfl (S.μ p x y).inv _ ≫
        (B.assoc le_rfl le_rfl le_rfl _ _ _).hom ≫
          B.mulLeft le_rfl le_rfl _ (S.μ p y z).hom ≫ (S.μ p x (y ⊗ z)).hom
      rw [← e, ← B.mulRight_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulRight])
    (by
      refine (S.cross_tensor g y z X).trans ?_
      simp only [Category.assoc]
      rfl)

/-- The exchange on the right commutes with regrouping of cells. -/
theorem rightExchange_regroup (X : B.Cell p q g) (Y : B.Cell q r g') (Z : B.Cell r s g'')
    (x y z : A) :
    (S.rightExchange (g.trans g') g'' (B.mul g g' X Y) Z (x ⊗ y) z).hom ≫
        B.mulRight (g.trans g') g'' (S.rightExchange g g' X Y x y).hom
            (B.mul g'' le_rfl Z ((S.obj s).obj z)) ≫
          (B.assoc g g' g'' (B.mul g le_rfl X ((S.obj q).obj x))
            (B.mul g' le_rfl Y ((S.obj r).obj y)) (B.mul g'' le_rfl Z ((S.obj s).obj z))).hom =
      (B.mulRight ((g.trans g').trans g'') le_rfl (B.assoc g g' g'' X Y Z).hom _ ≫
          B.mulLeft ((g.trans g').trans g'') le_rfl _ ((S.obj s).map (α_ x y z).hom)) ≫
        (S.rightExchange g (g'.trans g'') X (B.mul g' g'' Y Z) x (y ⊗ z)).hom ≫
          B.mulLeft g (g'.trans g'') _ (S.rightExchange g' g'' Y Z y z).hom := by
  rw [S.rightExchange_hom, S.rightExchange_hom, S.rightExchange_hom, S.rightExchange_hom,
    S.cross_comp_inv g' g'']
  exact rightMiddle_regroup (B := CollagePoints B) (m₁ := cellArrow X) (m₂ := cellArrow Y)
    (m₃ := cellArrow Z) (y₁ := cellArrow ((S.obj q).obj x)) (S.μArrow s x y) (S.μArrow s y z)
    (S.μArrow s (x ⊗ y) z) (S.μArrow s x (y ⊗ z)) (S.μArrow r x y)
    ((S.obj s).map (α_ x y z).hom) (S.cross g' x Y).inv (S.cross g'' x Z).inv
    (S.cross g'' y Z).inv (S.cross g'' (x ⊗ y) Z).inv
    (by
      have e := S.μ_assoc s x y z
      change _ = (S.μ s (x ⊗ y) z).inv ≫ B.mulRight le_rfl le_rfl (S.μ s x y).inv _ ≫
        (B.assoc le_rfl le_rfl le_rfl _ _ _).hom ≫
          B.mulLeft le_rfl le_rfl _ (S.μ s y z).hom ≫ (S.μ s x (y ⊗ z)).hom
      rw [← e, ← B.mulRight_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulRight])
    (S.cross_tensor_inv g'' x y Z)

end CentralSystem

end BraidedDualizability.BrTensModel

end
