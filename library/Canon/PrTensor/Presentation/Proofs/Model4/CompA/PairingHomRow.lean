import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRow
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompatActions

/-!
# Morphisms of pairings on the balanced bifunctors

The comparison of a product of morphisms of collages turns exchanges and pairs of maps of the
target into those of the source. With the three comparisons of a morphism of pairings, the outer
comparisons and the balancing of the balanced bifunctor of the target pairing lie over those of
the source, so the comparisons of products form a square of balanced bifunctors on every cell.

## Main definitions

* `BraidedDualizability.BrTensModel.prodMap`: the comparison of a product of two cells.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.liesOver_outerLeft`,
  `BraidedDualizability.BrTensModel.CentredPairing.Hom.liesOver_outerRight`: outer comparisons.
* `BraidedDualizability.BrTensModel.CentredPairing.Hom.liesOver_balance`: balancings.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

section Product

variable {B₁ B₂ C B₁' B₂' C' : Collage k Q} {Φ : CollageProduct B₁ B₂ C}
  {Φ' : CollageProduct B₁' B₂' C'} {F : CollageHom B₁ B₁'} {G : CollageHom B₂ B₂'}
  {H : CollageHom C C'} (Ψ : CollageProductHom Φ Φ' F G H) {i j l : Q} {h : i ≤ j} {h' : j ≤ l}

/-- The comparison of a product of two cells from those of the factors. -/
def prodMap {X : B₁.Cell i j h} {Y : B₂.Cell i j h} {X' : B₁'.Cell i j h} {Y' : B₂'.Cell i j h}
    (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (G.app i j h).obj Y) :
    Φ'.obj h X' Y' ⟶ (H.app i j h).obj (Φ.obj h X Y) :=
  Φ'.map h a b ≫ (Ψ.iso h X Y).hom

/-- Two cells compared by identities are compared by the comparison of products. -/
theorem prodMap_id (X : B₁.Cell i j h) (Y : B₂.Cell i j h) :
    prodMap Ψ (𝟙 ((F.app i j h).obj X)) (𝟙 ((G.app i j h).obj Y)) = (Ψ.iso h X Y).hom := by
  rw [prodMap, Φ'.map_id, Category.id_comp]

/-- A pair of maps over a pair of maps lies over its product. -/
theorem LiesOver.prodMap {X U : B₁.Cell i j h} {X' U' : B₁'.Cell i j h}
    {Y V : B₂.Cell i j h} {Y' V' : B₂'.Cell i j h} {a : X' ⟶ (F.app i j h).obj X}
    {c : U' ⟶ (F.app i j h).obj U} {b : Y' ⟶ (G.app i j h).obj Y}
    {d : V' ⟶ (G.app i j h).obj V} {f' : X' ⟶ U'} {f : X ⟶ U} {g' : Y' ⟶ V'} {g : Y ⟶ V}
    (e₁ : LiesOver F a c f' f) (e₂ : LiesOver G b d g' g) :
    LiesOver H (BrTensModel.prodMap Ψ a b) (BrTensModel.prodMap Ψ c d) (Φ'.map h f' g')
      (Φ.map h f g) := by
  unfold LiesOver at e₁ e₂ ⊢
  unfold BrTensModel.prodMap
  rw [Φ'.map_comp_assoc, e₁, e₂, ← Φ'.map_comp_assoc, Ψ.iso_naturality, Category.assoc]

/-- The exchange lies over the exchange. -/
theorem liesOver_interchange {X : B₁.Cell i j h} {Y : B₂.Cell i j h} {U : B₁.Cell j l h'}
    {V : B₂.Cell j l h'} {X' : B₁'.Cell i j h} {Y' : B₂'.Cell i j h} {U' : B₁'.Cell j l h'}
    {V' : B₂'.Cell j l h'} (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (G.app i j h).obj Y)
    (c : U' ⟶ (F.app j l h').obj U) (d : V' ⟶ (G.app j l h').obj V) :
    LiesOver H (pairMap H h h' (prodMap Ψ a b) (prodMap Ψ c d))
      (prodMap Ψ (pairMap F h h' a c) (pairMap G h h' b d))
      (Φ'.interchange h h' X' Y' U' V').hom (Φ.interchange h h' X Y U V).hom := by
  unfold LiesOver pairMap prodMap
  have n : C'.mulHom h h' (Φ'.map h a b) (Φ'.map h' c d) ≫ (Φ'.interchange h h' _ _ _ _).hom =
      (Φ'.interchange h h' X' Y' U' V').hom ≫
        Φ'.map (h.trans h') (B₁'.mulHom h h' a c) (B₂'.mulHom h h' b d) :=
    Φ'.interchange_naturality h h' a b c d
  rw [← Φ'.map_comp_assoc, ← reassoc_of% n, Ψ.iso_comp, C'.mulHom_comp_assoc,
    Category.assoc]

/-- The exchange followed by maps of the factors lies over the same of the source. -/
theorem LiesOver.actHom {X : B₁.Cell i j h} {Y : B₂.Cell i j h} {U : B₁.Cell j l h'}
    {V : B₂.Cell j l h'} {X' : B₁'.Cell i j h} {Y' : B₂'.Cell i j h} {U' : B₁'.Cell j l h'}
    {V' : B₂'.Cell j l h'} {a : X' ⟶ (F.app i j h).obj X} {b : Y' ⟶ (G.app i j h).obj Y}
    {c : U' ⟶ (F.app j l h').obj U} {d : V' ⟶ (G.app j l h').obj V}
    {W : B₁.Cell i l (h.trans h')} {W' : B₁'.Cell i l (h.trans h')}
    {Z : B₂.Cell i l (h.trans h')} {Z' : B₂'.Cell i l (h.trans h')}
    {w : W' ⟶ (F.app i l (h.trans h')).obj W} {z : Z' ⟶ (G.app i l (h.trans h')).obj Z}
    {f' : B₁'.mul h h' X' U' ⟶ W'} {f : B₁.mul h h' X U ⟶ W}
    {g' : B₂'.mul h h' Y' V' ⟶ Z'} {g : B₂.mul h h' Y V ⟶ Z}
    (e₁ : LiesOver F (pairMap F h h' a c) w f' f) (e₂ : LiesOver G (pairMap G h h' b d) z g' g) :
    LiesOver H (pairMap H h h' (BrTensModel.prodMap Ψ a b) (BrTensModel.prodMap Ψ c d))
      (BrTensModel.prodMap Ψ w z) (BrTensModel.actHom Φ' h h' f' g')
      (BrTensModel.actHom Φ h h' f g) :=
  (liesOver_interchange Ψ a b c d).comp (e₁.prodMap Ψ e₂)

/-- The comparison of products commutes with the inverse exchanges. -/
theorem prodMap_interchange_inv (h : i ≤ j) (h' : j ≤ l) (X : B₁.Cell i j h) (Y : B₂.Cell i j h)
    (X' : B₁.Cell j l h') (Y' : B₂.Cell j l h') :
    (Φ'.interchange h h' _ _ _ _).inv ≫
        C'.mulHom h h' (Ψ.iso h X Y).hom (Ψ.iso h' X' Y').hom ≫ (H.μ h h' _ _).hom =
      prodMap Ψ (F.μ h h' X X').hom (G.μ h h' Y Y').hom ≫
        (H.app i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').inv := by
  rw [prodMap, Category.assoc, Iso.inv_comp_eq, reassoc_of% (Ψ.iso_comp h h' X Y X' Y'),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The comparison of products respects the inverse comparisons of units. -/
theorem prodMap_unit_inv (i : Q) :
    (Φ'.unitIso i).inv ≫ (H.ε i).hom =
      prodMap Ψ (F.ε i).hom (G.ε i).hom ≫ (H.app i i le_rfl).map (Φ.unitIso i).inv := by
  rw [prodMap, Category.assoc, Iso.inv_comp_eq, reassoc_of% (Ψ.iso_unit i), ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

end Product

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃]
  {X X' : CentredCollage k Q A₁ A₂} {Y Y' : CentredCollage k Q A₂ A₃}
  {Z Z' : CentredCollage k Q A₁ A₃}

namespace CentredPairing.Hom

variable {T : CentredPairing X Y Z} {T' : CentredPairing X' Y' Z'} (F : Hom T T') {p q : Q}
  (g : p ≤ q) {m : X.collage.Cell p q g} {n : Y.collage.Cell p q g}
  {m' : X'.collage.Cell p q g} {n' : Y'.collage.Cell p q g}
  (x : m' ⟶ (F.fst.hom.app p q g).obj m) (y : n' ⟶ (F.snd.hom.app p q g).obj n)

/-- The comparison of `A₁` lies over that of the source. -/
theorem liesOver_left (q : Q) (a : A₁) :
    LiesOver F.target.hom (F.target.left.iso q a).hom
      (prodMap F.prod (F.fst.left.iso q a).hom (F.snd.hom.ε q).hom) (T'.left q a).hom
      (T.left q a).hom :=
  (F.left_comm q a).symm

/-- The comparison of `A₃` lies over that of the source. -/
theorem liesOver_right (q : Q) (e : A₃) :
    LiesOver F.target.hom (F.target.right.iso q e).hom
      (prodMap F.prod (F.fst.hom.ε q).hom (F.snd.right.iso q e).hom) (T'.right q e).hom
      (T.right q e).hom :=
  (F.right_comm q e).symm

/-- The comparison of `A₂` lies over that of the source. -/
theorem liesOver_middle (q : Q) (b : A₂) :
    LiesOver F.target.hom (prodMap F.prod (F.fst.right.iso q b).hom (F.snd.hom.ε q).hom)
      (prodMap F.prod (F.fst.hom.ε q).hom (F.snd.left.iso q b).hom) (T'.middle q b).hom
      (T.middle q b).hom :=
  (F.middle_comm q b).symm.trans (Category.assoc _ _ _).symm

/-- Linearity over `A₁` of the target lies over that of the source. -/
theorem liesOver_outerLeft (a : A₁) :
    LiesOver F.target.hom
      (pairMap F.target.hom le_rfl g (F.target.left.iso p a).hom (prodMap F.prod x y))
      (prodMap F.prod (pairMap F.fst.hom le_rfl g (F.fst.left.iso p a).hom x) y)
      (T'.outerLeft g a m' n').hom (T.outerLeft g a m n).hom := by
  rw [T'.outerLeft_hom, T.outerLeft_hom]
  exact ((F.liesOver_left p a).mulRight _).comp
    ((LiesOver.refl _).actHom F.prod (LiesOver.leftUnitor y))

/-- Linearity over `A₃` of the target lies over that of the source. -/
theorem liesOver_outerRight (e : A₃) :
    LiesOver F.target.hom
      (pairMap F.target.hom g le_rfl (prodMap F.prod x y) (F.target.right.iso q e).hom)
      (prodMap F.prod x (pairMap F.snd.hom g le_rfl y (F.snd.right.iso q e).hom))
      (T'.outerRight g m' n' e).hom (T.outerRight g m n e).hom := by
  rw [T'.outerRight_hom, T.outerRight_hom]
  exact ((F.liesOver_right q e).mulLeft _).comp
    ((LiesOver.rightUnitor x).actHom F.prod (LiesOver.refl _))

/-- The balancing of the target lies over that of the source. -/
theorem liesOver_balance (b : A₂) :
    LiesOver F.target.hom
      (prodMap F.prod (pairMap F.fst.hom g le_rfl x (F.fst.right.iso q b).hom) y)
      (prodMap F.prod x (pairMap F.snd.hom le_rfl g (F.snd.left.iso p b).hom y))
      (T'.balance g m' b n').hom (T.balance g m b n).hom :=
  (LiesOver.symm (f' := actIso T'.prod g le_rfl (Iso.refl _) (Y'.collage.ru g n'))
      (f := actIso T.prod g le_rfl (Iso.refl _) (Y.collage.ru g n))
      ((LiesOver.refl _).actHom F.prod (LiesOver.rightUnitor y))).comp
    (((F.liesOver_middle q b).mulLeft _).comp
      ((LiesOver.rightUnitor x).actHom F.prod (F.snd.left.liesOver_cross g b y).symm))

end CentredPairing.Hom

end BraidedDualizability.BrTensModel

end
