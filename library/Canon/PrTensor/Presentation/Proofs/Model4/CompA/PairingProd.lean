import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneData
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingCrossingLaws
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredProduct

/-!
# Composition along the preorder in the plane of a pairing

Composition of triangles along the preorder is a product of collages, and the units along the
preorder are points.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.vprod`: the product.
* `BraidedDualizability.BrTensModel.CentredPairing.vpoint`: the points.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

section Units

variable {P : Type} [Preorder P] (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)

/-- A morphism out of a composite absorbs a left unit of the first factor. -/
theorem lu_absorb (U : B.Cell i j h) (V : B.Cell j l h') {W : B.Cell i l (h.trans h')}
    (u : B.mul h h' U V ⟶ W) :
    B.mulRight h h' (B.lu h U).hom V ≫ u =
      (B.assoc le_rfl h h' (B.unit i) U V).hom ≫
        B.mulLeft le_rfl (h.trans h') (B.unit i) u ≫ (B.lu (h.trans h') W).hom := by
  rw [B.lu_naturality, ← Category.assoc, B.assoc_lu]

/-- A morphism out of a composite absorbs a right unit of the second factor. -/
theorem ru_absorb (U : B.Cell i j h) (V : B.Cell j l h') {W : B.Cell i l (h.trans h')}
    (u : B.mul h h' U V ⟶ W) :
    B.mulRight (h.trans h') le_rfl u (B.unit l) ≫ (B.ru (h.trans h') W).hom =
      (B.assoc h h' le_rfl U V (B.unit l)).hom ≫
        B.mulLeft h h' U (B.ru h' V).hom ≫ u := by
  rw [B.ru_naturality, ← Category.assoc (B.assoc h h' le_rfl U V (B.unit l)).hom, B.assoc_ru]

end Units

namespace CentredPairing

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X : CentredCollage k Q A₁.Obj A₂.Obj} {Y : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z : CentredCollage k Q A₁.Obj A₃.Obj} (T : CentredPairing X Y Z)

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

set_option maxHeartbeats 1600000 in
-- the laws are checked on each of the fifteen monotone quadruples of points
/-- Composition along the preorder as a product of collages. -/
def vprod {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    CollageProduct (T.triangle p q g) (T.triangle q r g') (T.triangle p r (g.trans g')) where
  functor i j h := T.prodFunctor g g' i j h
  cocontinuous_left i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (Collage.point A₁).cocontinuous_left (i := 0) le_rfl le_rfl
    · exact X.collage.cocontinuous_left g g'
    · exact Z.collage.cocontinuous_left g g'
    · exact (Collage.point A₂).cocontinuous_left (i := 0) le_rfl le_rfl
    · exact Y.collage.cocontinuous_left g g'
    · exact (Collage.point A₃).cocontinuous_left (i := 0) le_rfl le_rfl
  cocontinuous_right i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (Collage.point A₁).cocontinuous_right (i := 0) le_rfl le_rfl
    · exact X.collage.cocontinuous_right g g'
    · exact Z.collage.cocontinuous_right g g'
    · exact (Collage.point A₂).cocontinuous_right (i := 0) le_rfl le_rfl
    · exact Y.collage.cocontinuous_right g g'
    · exact (Collage.point A₃).cocontinuous_right (i := 0) le_rfl le_rfl
  interchange h h' c d c' d' := T.prodInterchange g g' h h' c d c' d'
  unitIso := T.prodUnitIso g g'
  interchange_naturality {i j l} h h' := by
    induction i, j, l, h, h' using Collage.forall_monotone_three
    · exact (X.product g g').interchange_naturality (i := 0) (j := 0) (l := 0)
        (by decide) (by decide)
    · exact (X.product g g').interchange_naturality (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (Z.product g g').interchange_naturality (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (X.product g g').interchange_naturality (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact fun {m₁ m₂} f {m₁' m₂'} f' {n₁ n₂} e {n₁' n₂'} e' ↦
        T.interchange_inv_naturality g g' f f' e e'
    · exact (Z.product g g').interchange_naturality (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (X.product g g').interchange_naturality (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (Y.product g g').interchange_naturality (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (Y.product g g').interchange_naturality (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (Y.product g g').interchange_naturality (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
  interchange_assoc {i j l v} h h' h'' := by
    induction i, j, l, v, h, h', h'' using Collage.forall_monotone_four
    · exact (X.product g g').interchange_assoc (i := 0) (j := 0) (l := 0)
        (p := 0) (by decide) (by decide) (by decide)
    · exact (X.product g g').interchange_assoc (i := 0) (j := 0) (l := 0)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (Z.product g g').interchange_assoc (i := 0) (j := 0) (l := 0)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (X.product g g').interchange_assoc (i := 0) (j := 0) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · intro a a' m m' n n'
      refine Eq.trans ?_ (T.interchange_assoc_left g g' m n m' n' a a')
      rw [← T.prod.map_app]
      rfl
    · exact (Z.product g g').interchange_assoc (i := 0) (j := 0) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (X.product g g').interchange_assoc (i := 0) (j := 1) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · intro m m' b b' n n'
      have e := T.interchange_assoc_middle g g' m n m' n' b b'
      rw [← T.prod.map_app, show T.prod.map (g.trans g') (𝟙 (X.collage.mul g g' m m'))
          (Y.left.leftExchange g g' b b' n n').hom =
          ((T.prod.functor p r (g.trans g')).obj (X.collage.mul g g' m m')).map
            (Y.left.leftExchange g g' b b' n n').hom from by simp [bimap]] at e
      exact e
    · intro m m' n n' e e'
      refine (T.interchange_assoc_right g g' m n m' n' e e').trans ?_
      rw [show T.prod.map (g.trans g') (𝟙 (X.collage.mul g g' m m'))
          (Y.right.rightExchange g g' n n' e e').hom =
          ((T.prod.functor p r (g.trans g')).obj (X.collage.mul g g' m m')).map
            (Y.right.rightExchange g g' n n' e e').hom from by simp [bimap]]
      rfl
    · exact (Z.product g g').interchange_assoc (i := 0) (j := 1) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (X.product g g').interchange_assoc (i := 1) (j := 1) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (Y.product g g').interchange_assoc (i := 0) (j := 0) (l := 0)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (Y.product g g').interchange_assoc (i := 0) (j := 0) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (Y.product g g').interchange_assoc (i := 0) (j := 1) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
    · exact (Y.product g g').interchange_assoc (i := 1) (j := 1) (l := 1)
        (p := 1) (by decide) (by decide) (by decide)
  interchange_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (X.product g g').interchange_lu (i := 0) (j := 0) (by decide)
    · exact (X.product g g').interchange_lu (i := 0) (j := 1) (by decide)
    · exact (Z.product g g').interchange_lu (i := 0) (j := 1) (by decide)
    · exact (X.product g g').interchange_lu (i := 1) (j := 1) (by decide)
    · exact (Y.product g g').interchange_lu (i := 0) (j := 1) (by decide)
    · exact (Y.product g g').interchange_lu (i := 1) (j := 1) (by decide)
  interchange_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (X.product g g').interchange_ru (i := 0) (j := 0) (by decide)
    · exact (X.product g g').interchange_ru (i := 0) (j := 1) (by decide)
    · exact (Z.product g g').interchange_ru (i := 0) (j := 1) (by decide)
    · exact (X.product g g').interchange_ru (i := 1) (j := 1) (by decide)
    · exact (Y.product g g').interchange_ru (i := 0) (j := 1) (by decide)
    · exact (Y.product g g').interchange_ru (i := 1) (j := 1) (by decide)

/-- The units along the preorder as a point of a triangle. -/
def vpoint (p : Q) : CollagePoint (T.triangle p p le_rfl) where
  cell := T.pointCell p
  compIso h h' := T.pointCompIso p h h'
  unitIso := T.pointUnitIso p
  compIso_assoc {i j l v} h h' h'' := by
    induction i, j, l, v, h, h', h'' using Collage.forall_monotone_four
    · exact (X.point p).compIso_assoc (i := 0) (j := 0) (l := 0) (p := 0)
        (by decide) (by decide) (by decide)
    · exact (X.point p).compIso_assoc (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (Z.point p).compIso_assoc (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (X.point p).compIso_assoc (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · rename_i h h' h''
      exact lu_absorb (T.triangle p p le_rfl) h' h'' (X.collage.unit p) (Y.collage.unit p)
        (T.prod.unitIso p).inv
    · exact (Z.point p).compIso_assoc (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (X.point p).compIso_assoc (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · rename_i h h' h''
      exact ((reassoc_of% ((T.triangle p p le_rfl).triangle h h'' (X.collage.unit p)
        (Y.collage.unit p))) (T.prod.unitIso p).inv).symm
    · rename_i h h' h''
      exact ru_absorb (T.triangle p p le_rfl) h h' (X.collage.unit p) (Y.collage.unit p)
        (T.prod.unitIso p).inv
    · exact (Z.point p).compIso_assoc (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (X.point p).compIso_assoc (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (Y.point p).compIso_assoc (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (Y.point p).compIso_assoc (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (Y.point p).compIso_assoc (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (Y.point p).compIso_assoc (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
  compIso_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (X.point p).compIso_lu (i := 0) (j := 0) (by decide)
    · exact (X.point p).compIso_lu (i := 0) (j := 1) (by decide)
    · exact (Z.point p).compIso_lu (i := 0) (j := 1) (by decide)
    · exact (X.point p).compIso_lu (i := 1) (j := 1) (by decide)
    · exact (Y.point p).compIso_lu (i := 0) (j := 1) (by decide)
    · exact (Y.point p).compIso_lu (i := 1) (j := 1) (by decide)
  compIso_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (X.point p).compIso_ru (i := 0) (j := 0) (by decide)
    · exact (X.point p).compIso_ru (i := 0) (j := 1) (by decide)
    · exact (Z.point p).compIso_ru (i := 0) (j := 1) (by decide)
    · exact (X.point p).compIso_ru (i := 1) (j := 1) (by decide)
    · exact (Y.point p).compIso_ru (i := 0) (j := 1) (by decide)
    · exact (Y.point p).compIso_ru (i := 1) (j := 1) (by decide)

end CentredPairing

end BraidedDualizability.BrTensModel

end
