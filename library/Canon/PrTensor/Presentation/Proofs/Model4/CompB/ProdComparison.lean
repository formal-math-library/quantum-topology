import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneData
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.ExchangeSquare
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.RowMap

/-!
# Morphisms of centred collages and composition along the preorder

A morphism of centred collages carries composition and units along the preorder, with the
comparisons of the morphism of collages on the cells and identities on the acting categories, and
these comparisons commute with the actions. So it gives the data of a morphism of planes.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.prodComparison`: compositions.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.pointComparison`: units.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.exchange_actLeft`, `exchange_actRight`:
  the comparisons of the actions commute with exchanges.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.prodComparison_comp`: the comparison of
  compositions commutes with the actions.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentralSystem.Compat

variable {B B' : Collage k Q} {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} {F : CollageHom B B'}
  {S : CentralSystem B A br} {S' : CentralSystem B' A br} (c : Compat F S S') {p q r : Q}

/-- The left comparisons commute with the exchange of an action past a composite of two cells. -/
theorem exchange_actLeft (g : p ≤ q) (g' : q ≤ r) (a b : A)
    (X : B.Cell p q g) (Y : B.Cell q r g') :
    (S'.leftExchange g g' a b ((F.app p q g).obj X) ((F.app q r g').obj Y)).hom ≫
        pairMap F g g' (c.actLeft g a X).hom (c.actLeft g' b Y).hom =
      (B'.mulLeft le_rfl (g.trans g') ((S'.obj p).obj (a ⊗ b)) (F.μ g g' X Y).hom ≫
          (c.actLeft (g.trans g') (a ⊗ b) (B.mul g g' X Y)).hom) ≫
        (F.app p r (g.trans g')).map (S.leftExchange g g' a b X Y).hom := by
  have key := (((c.liesOver_μ p a b).symm.mulHom
      (LiesOver.refl (pairMap F g g' (𝟙 ((F.app p q g).obj X))
        (𝟙 ((F.app q r g').obj Y))))).comp
    (LiesOver.middleExchange (c.iso p a).hom (c.iso p b).hom
      (𝟙 ((F.app p q g).obj X)) (𝟙 ((F.app p q g).obj X)) (c.iso q b).hom
      (𝟙 ((F.app q r g').obj Y)) (c.liesOver_cross g b (𝟙 _)))).eq
  have e : pairMap F g g' (𝟙 ((F.app p q g).obj X)) (𝟙 ((F.app q r g').obj Y)) =
      (F.μ g g' X Y).hom := by
    simp [pairMap]
  rw [e] at key
  simp only [CentralSystem.leftExchange, Iso.trans_hom, Collage.mulIso_hom, Iso.symm_hom,
    Iso.refl_hom, middleIso_hom]
  exact key.trans (congrArg (· ≫ _) (pairMap_eq_mulLeft _ _ _ _ _))

/-- The right comparisons commute with the exchange of an action past a composite of two cells. -/
theorem exchange_actRight (g : p ≤ q) (g' : q ≤ r) (X : B.Cell p q g)
    (Y : B.Cell q r g') (a b : A) :
    (S'.rightExchange g g' ((F.app p q g).obj X) ((F.app q r g').obj Y) a b).hom ≫
        pairMap F g g' (c.actRight g X a).hom (c.actRight g' Y b).hom =
      (B'.mulRight (g.trans g') le_rfl (F.μ g g' X Y).hom
            ((S'.obj r).obj (a ⊗ b)) ≫
          (c.actRight (g.trans g') (B.mul g g' X Y) (a ⊗ b)).hom) ≫
        (F.app p r (g.trans g')).map (S.rightExchange g g' X Y a b).hom := by
  have key := (((LiesOver.refl (pairMap F g g' (𝟙 ((F.app p q g).obj X))
        (𝟙 ((F.app q r g').obj Y)))).mulHom (c.liesOver_μ r a b).symm).comp
    (LiesOver.middleExchange (𝟙 ((F.app p q g).obj X)) (𝟙 ((F.app q r g').obj Y))
      (c.iso r a).hom (c.iso q a).hom (𝟙 ((F.app q r g').obj Y))
      (c.iso r b).hom (c.liesOver_cross g' a (𝟙 _)).symm)).eq
  have e : pairMap F g g' (𝟙 ((F.app p q g).obj X)) (𝟙 ((F.app q r g').obj Y)) =
      (F.μ g g' X Y).hom := by
    simp [pairMap]
  rw [e] at key
  simp only [CentralSystem.rightExchange, Iso.trans_hom, Collage.mulIso_hom, Iso.symm_hom,
    Iso.refl_hom, middleIso_hom]
  exact key.trans (congrArg (· ≫ _) (pairMap_eq_mulRight _ _ _ _ _))

end CentralSystem.Compat

namespace CentredCollage.Hom

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj} (F : Hom M N) {p q r s : Q}

/-- The comparison of compositions along the preorder. -/
def prodComparison (g : p ≤ q) (g' : q ≤ r) : ∀ {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) (Y : (M.row q r g').Cell i j h),
    ((N.prodFunctor g g' i j h).obj (((F.rowHom p q g).app i j h).obj X)).obj
        (((F.rowHom q r g').app i j h).obj Y) ≅
      ((F.rowHom p r (g.trans g')).app i j h).obj (((M.prodFunctor g g' i j h).obj X).obj Y) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun _ _ ↦ Iso.refl _
  | 0, 1, _ => fun X Y ↦ (F.hom.μ g g' X Y :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => fun _ _ ↦ Iso.refl _

/-- The comparison of units along the preorder. -/
def pointComparison (p : Q) : ∀ {i j : Fin 2} (h : i ≤ j),
    N.pointCell p i j h ≅ ((F.rowHom p p le_rfl).app i j h).obj (M.pointCell p i j h) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => Iso.refl _
  | 0, 1, _ => (F.hom.ε p :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Iso.refl _

/-- The comparison of compositions along the preorder commutes with the actions. -/
theorem prodComparison_comp (g : p ≤ q) (g' : q ≤ r) {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : (M.row p q g).Cell i j h) (Y : (M.row q r g').Cell i j h)
    (X' : (M.row p q g).Cell j l h') (Y' : (M.row q r g').Cell j l h') :
    (N.prodInterchange g g' h h' (((F.rowHom p q g).app i j h).obj X)
          (((F.rowHom q r g').app i j h).obj Y) (((F.rowHom p q g).app j l h').obj X')
          (((F.rowHom q r g').app j l h').obj Y')).hom ≫
        bimap (N.prodFunctor g g' i l (h.trans h')) ((F.rowHom p q g).μ h h' X X').hom
            ((F.rowHom q r g').μ h h' Y Y').hom ≫
          (F.prodComparison g g' (h.trans h') _ _).hom =
      (N.row p r (g.trans g')).mulHom h h' (F.prodComparison g g' h X Y).hom
          (F.prodComparison g g' h' X' Y').hom ≫
        ((F.rowHom p r (g.trans g')).μ h h' _ _).hom ≫
          ((F.rowHom p r (g.trans g')).app i l (h.trans h')).map
            (M.prodInterchange g g' h h' X Y X' Y').hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
    fin_cases l <;> (try exact absurd h' (by decide))
  · change A.Obj at X Y X' Y'
    change tensorμ X Y X' Y' ≫ ((𝟙 (X ⊗ X')) ▷ (Y ⊗ Y') ≫ (X ⊗ X') ◁ 𝟙 (Y ⊗ Y')) ≫ 𝟙 _ =
      ((𝟙 (X ⊗ Y)) ▷ (X' ⊗ Y') ≫ (X ⊗ Y) ◁ 𝟙 (X' ⊗ Y')) ≫ 𝟙 _ ≫ tensorμ X Y X' Y'
    simp
  · refine (F.left.exchange_actLeft g g' X Y X' Y').trans ?_
    rw [Category.assoc]
    exact congrArg (· ≫ _) ((N.row p r (g.trans g')).mulHom_id_left h h' _
      (F.prodComparison g g' h' X' Y').hom).symm
  · refine (F.right.exchange_actRight g g' X Y X' Y').trans ?_
    rw [Category.assoc]
    exact congrArg (· ≫ _) ((N.row p r (g.trans g')).mulHom_id_right h h'
      (F.prodComparison g g' h X Y).hom _).symm
  · change A'.Obj at X Y X' Y'
    change tensorμ X Y X' Y' ≫ ((𝟙 (X ⊗ X')) ▷ (Y ⊗ Y') ≫ (X ⊗ X') ◁ 𝟙 (Y ⊗ Y')) ≫ 𝟙 _ =
      ((𝟙 (X ⊗ Y)) ▷ (X' ⊗ Y') ≫ (X ⊗ Y) ◁ 𝟙 (X' ⊗ Y')) ≫ 𝟙 _ ≫ tensorμ X Y X' Y'
    simp

/-- The comparison of compositions is natural in the first variable. -/
theorem prodComparison_naturality_left (g : p ≤ q) (g' : q ≤ r) {i j : Fin 2} (h : i ≤ j)
    {X X' : (M.row p q g).Cell i j h} (f : X ⟶ X') (Y : (M.row q r g').Cell i j h) :
    ((N.prodFunctor g g' i j h).map (((F.rowHom p q g).app i j h).map f)).app
          (((F.rowHom q r g').app i j h).obj Y) ≫ (F.prodComparison g g' h X' Y).hom =
      (F.prodComparison g g' h X Y).hom ≫ ((F.rowHom p r (g.trans g')).app i j h).map
        (((M.prodFunctor g g' i j h).map f).app Y) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact (CollageHom.id (Collage.point A)).μ_naturality_left (i := 0) (j := 0) (l := 0)
      le_rfl le_rfl f Y
  · exact F.hom.μ_naturality_left g g' f Y
  · exact (CollageHom.id (Collage.point A')).μ_naturality_left (i := 0) (j := 0) (l := 0)
      le_rfl le_rfl f Y

/-- The comparison of compositions is natural in the second variable. -/
theorem prodComparison_naturality_right (g : p ≤ q) (g' : q ≤ r) {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) {Y Y' : (M.row q r g').Cell i j h} (f : Y ⟶ Y') :
    ((N.prodFunctor g g' i j h).obj (((F.rowHom p q g).app i j h).obj X)).map
          (((F.rowHom q r g').app i j h).map f) ≫ (F.prodComparison g g' h X Y').hom =
      (F.prodComparison g g' h X Y).hom ≫ ((F.rowHom p r (g.trans g')).app i j h).map
        (((M.prodFunctor g g' i j h).obj X).map f) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact (CollageHom.id (Collage.point A)).μ_naturality_right (i := 0) (j := 0) (l := 0)
      le_rfl le_rfl X f
  · exact F.hom.μ_naturality_right g g' X f
  · exact (CollageHom.id (Collage.point A')).μ_naturality_right (i := 0) (j := 0) (l := 0)
      le_rfl le_rfl X f

/-- The comparison of compositions respects the units of the acting categories. -/
theorem prodComparison_unit (g : p ≤ q) (g' : q ≤ r) (i : Fin 2) :
    (N.prodUnitIso g g' i).hom ≫
        bimap (N.prodFunctor g g' i i le_rfl) ((F.rowHom p q g).ε i).hom
            ((F.rowHom q r g').ε i).hom ≫ (F.prodComparison g g' le_rfl _ _).hom =
      ((F.rowHom p r (g.trans g')).ε i).hom ≫
        ((F.rowHom p r (g.trans g')).app i i le_rfl).map (M.prodUnitIso g g' i).hom := by
  fin_cases i
  · change (λ_ (𝟙_ A.Obj)).inv ≫ ((𝟙 (𝟙_ A.Obj)) ▷ 𝟙_ A.Obj ≫ 𝟙_ A.Obj ◁ 𝟙 (𝟙_ A.Obj)) ≫ 𝟙 _ =
      𝟙 _ ≫ (λ_ (𝟙_ A.Obj)).inv
    simp
  · change (λ_ (𝟙_ A'.Obj)).inv ≫
        ((𝟙 (𝟙_ A'.Obj)) ▷ 𝟙_ A'.Obj ≫ 𝟙_ A'.Obj ◁ 𝟙 (𝟙_ A'.Obj)) ≫ 𝟙 _ =
      𝟙 _ ≫ (λ_ (𝟙_ A'.Obj)).inv
    simp

/-- The comparison of units along the preorder commutes with the actions. -/
theorem pointComparison_comp (p : Q) {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) :
    (N.pointCompIso p h h').hom ≫ (F.pointComparison p (h.trans h')).hom =
      (N.row p p le_rfl).mulHom h h' (F.pointComparison p h).hom (F.pointComparison p h').hom ≫
        ((F.rowHom p p le_rfl).μ h h' _ _).hom ≫
          ((F.rowHom p p le_rfl).app i l (h.trans h')).map (M.pointCompIso p h h').hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
    fin_cases l <;> (try exact absurd h' (by decide))
  · exact (LiesOver.leftUnitor (F := CollageHom.id (Collage.point A)) (i := 0) (j := 0)
      (h := le_rfl) (X := 𝟙_ A.Obj) (𝟙 _)).eq.trans (Category.assoc _ _ _)
  · exact (LiesOver.leftUnitor (F := F.rowHom p p le_rfl) (F.pointComparison p h').hom).eq.trans
      (Category.assoc _ _ _)
  · exact (LiesOver.rightUnitor (F := F.rowHom p p le_rfl) (F.pointComparison p h).hom).eq.trans
      (Category.assoc _ _ _)
  · exact (LiesOver.leftUnitor (F := CollageHom.id (Collage.point A')) (i := 0) (j := 0)
      (h := le_rfl) (X := 𝟙_ A'.Obj) (𝟙 _)).eq.trans (Category.assoc _ _ _)

/-- The comparison of units along the preorder respects the units of the acting categories. -/
theorem pointComparison_unit (p : Q) (i : Fin 2) :
    (N.pointUnitIso p i).hom ≫ (F.pointComparison p le_rfl).hom =
      ((F.rowHom p p le_rfl).ε i).hom ≫
        ((F.rowHom p p le_rfl).app i i le_rfl).map (M.pointUnitIso p i).hom := by
  fin_cases i <;> rfl

/-- The comparison of compositions is associative. -/
theorem prodComparison_assoc (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) (Y : (M.row q r g').Cell i j h)
    (Z : (M.row r s g'').Cell i j h) :
    ((N.prodFunctor (g.trans g') g'' i j h).map (F.prodComparison g g' h X Y).hom).app
          (((F.rowHom r s g'').app i j h).obj Z) ≫
        (F.prodComparison (g.trans g') g'' h
            (((M.prodFunctor g g' i j h).obj X).obj Y) Z).hom ≫
          ((F.rowHom p s ((g.trans g').trans g'')).app i j h).map
            (M.planeAssoc g g' g'' h X Y Z).hom =
      (N.planeAssoc g g' g'' h _ _ _).hom ≫
        ((N.prodFunctor g (g'.trans g'') i j h).obj (((F.rowHom p q g).app i j h).obj X)).map
            (F.prodComparison g' g'' h Y Z).hom ≫
          (F.prodComparison g (g'.trans g'') h X
            (((M.prodFunctor g' g'' i j h).obj Y).obj Z)).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact (CollageHom.id (Collage.point A)).μ_assoc (i := 0) (j := 0) (l := 0) (p := 0)
      le_rfl le_rfl le_rfl X Y Z
  · exact F.hom.μ_assoc g g' g'' X Y Z
  · exact (CollageHom.id (Collage.point A')).μ_assoc (i := 0) (j := 0) (l := 0) (p := 0)
      le_rfl le_rfl le_rfl X Y Z

/-- The comparison of compositions is unital on the left. -/
theorem prodComparison_leftUnitor (g : p ≤ q) {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) :
    ((N.prodFunctor le_rfl g i j h).map (F.pointComparison p h).hom).app
          (((F.rowHom p q g).app i j h).obj X) ≫
        (F.prodComparison le_rfl g h (M.pointCell p i j h) X).hom ≫
          ((F.rowHom p q g).app i j h).map ((M.planeLeftUnitor g h).hom.app X) =
      (N.planeLeftUnitor g h).hom.app (((F.rowHom p q g).app i j h).obj X) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact (CollageHom.id (Collage.point A)).μ_lu (i := 0) (j := 0) le_rfl X
  · exact F.hom.μ_lu g X
  · exact (CollageHom.id (Collage.point A')).μ_lu (i := 0) (j := 0) le_rfl X

/-- The comparison of compositions is unital on the right. -/
theorem prodComparison_rightUnitor (g : p ≤ q) {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) :
    ((N.prodFunctor g le_rfl i j h).obj (((F.rowHom p q g).app i j h).obj X)).map
          (F.pointComparison q h).hom ≫
        (F.prodComparison g le_rfl h X (M.pointCell q i j h)).hom ≫
          ((F.rowHom p q g).app i j h).map ((M.planeRightUnitor g h).hom.app X) =
      (N.planeRightUnitor g h).hom.app (((F.rowHom p q g).app i j h).obj X) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact (CollageHom.id (Collage.point A)).μ_ru (i := 0) (j := 0) le_rfl X
  · exact F.hom.μ_ru g X
  · exact (CollageHom.id (Collage.point A')).μ_ru (i := 0) (j := 0) le_rfl X

/-- Over a point of the preorder the morphism of rows is an equivalence on every box. -/
theorem isEquivalence_rowHom (p : Q) (i j : Fin 2) (h : i ≤ j) :
    ((F.rowHom p p le_rfl).app i j h).IsEquivalence := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact inferInstanceAs (𝟭 A.Obj).IsEquivalence
  · exact F.hom.isEquivalence p
  · exact inferInstanceAs (𝟭 A'.Obj).IsEquivalence

variable {F} {G : Hom M N} (η : F ⟶ G)

/-- Icons of rows commute with the comparisons of compositions. -/
theorem rowIcon_prodComparison (g : p ≤ q) (g' : q ≤ r) {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) (Y : (M.row q r g').Cell i j h) :
    (F.prodComparison g g' h X Y).hom ≫ ((rowIcon p r (g.trans g') η).app i j h).app
        (((M.prodFunctor g g' i j h).obj X).obj Y) =
      bimap (N.prodFunctor g g' i j h) (((rowIcon p q g η).app i j h).app X)
          (((rowIcon q r g' η).app i j h).app Y) ≫ (G.prodComparison g g' h X Y).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact ((𝟙 (CollageHom.id (Collage.point A)) : CollageHom.id (Collage.point A) ⟶ _).μ_comm
      (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y).trans (Category.assoc _ _ _).symm
  · exact (η.icon.μ_comm g g' X Y).trans (Category.assoc _ _ _).symm
  · exact ((𝟙 (CollageHom.id (Collage.point A')) : CollageHom.id (Collage.point A') ⟶ _).μ_comm
      (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y).trans (Category.assoc _ _ _).symm

/-- Icons of rows commute with the comparisons of units. -/
theorem rowIcon_pointComparison (p : Q) {i j : Fin 2} (h : i ≤ j) :
    (F.pointComparison p h).hom ≫
        ((rowIcon p p le_rfl η).app i j h).app (M.pointCell p i j h) =
      (G.pointComparison p h).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact Category.comp_id _
  · exact η.icon.ε_comm p
  · exact Category.comp_id _

/-- On the boxes where one category acts the icon of rows is the identity. -/
theorem isIso_rowIcon (g : p ≤ q) (i : Fin 2) (X : (M.row p q g).Cell i i le_rfl) :
    IsIso (((rowIcon p q g η).app i i le_rfl).app X) := by
  fin_cases i
  · exact inferInstanceAs (IsIso (𝟙 (X : A.Obj)))
  · exact inferInstanceAs (IsIso (𝟙 (X : A'.Obj)))

/-- Over a point of the preorder the icon of rows is invertible if that of the cells is. -/
theorem isIso_rowIcon_point (p : Q)
    (hη : ∀ X : M.collage.Cell p p le_rfl, IsIso ((η.icon.app p p le_rfl).app X))
    {i j : Fin 2} (h : i ≤ j) (X : (M.row p p le_rfl).Cell i j h) :
    IsIso (((rowIcon p p le_rfl η).app i j h).app X) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact isIso_rowIcon η le_rfl 0 X
  · exact hη X
  · exact isIso_rowIcon η le_rfl 1 X

end CentredCollage.Hom

end BraidedDualizability.BrTensModel

end
