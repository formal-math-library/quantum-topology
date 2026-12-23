import Canon.PrTensor.Presentation.Proofs.Model4.CompB.RowMap
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredRowProduct

/-!
# The rows of a product of morphisms of centred collages

A product of morphisms of centred collages is, on every row of the planes, a product of the
morphisms of rows: identities at the two vertices and the comparisons of the product on the
edge.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredProductHom.rowProductHom`: the product on a row.

## Main results

* `BraidedDualizability.BrTensModel.CentredProductHom.rowIso_comm`: icons of products.
* `BraidedDualizability.BrTensModel.productPair_pairMap`: a product of morphisms of collages
  compares composites of cells given by comparisons of the factors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

section Pair

variable {P : Type} [Preorder P] {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
  {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
  {H : CollageHom C C'} (e : CollageProductHom Φ Φ' F G H)

/-- Two comparisons that agree through a product of morphisms agree on the composite. -/
theorem productPair_pairMap {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h} {X₁' : A'.Cell i j h}
    {X₂' : B'.Cell i j h} {X' : C'.Cell i j h} {a : X ⟶ Φ.obj h X₁ X₂}
    {a' : X' ⟶ Φ'.obj h X₁' X₂'} {f : X₁' ⟶ (F.app i j h).obj X₁}
    {g : X₂' ⟶ (G.app i j h).obj X₂} {u : X' ⟶ (H.app i j h).obj X}
    (w : a' ≫ Φ'.map h f g ≫ (e.iso h X₁ X₂).hom = u ≫ (H.app i j h).map a)
    {Y₁ : A.Cell j l h'} {Y₂ : B.Cell j l h'} {Y : C.Cell j l h'} {Y₁' : A'.Cell j l h'}
    {Y₂' : B'.Cell j l h'} {Y' : C'.Cell j l h'} {b : Y ⟶ Φ.obj h' Y₁ Y₂}
    {b' : Y' ⟶ Φ'.obj h' Y₁' Y₂'} {f' : Y₁' ⟶ (F.app j l h').obj Y₁}
    {g' : Y₂' ⟶ (G.app j l h').obj Y₂} {v : Y' ⟶ (H.app j l h').obj Y}
    (w' : b' ≫ Φ'.map h' f' g' ≫ (e.iso h' Y₁ Y₂).hom = v ≫ (H.app j l h').map b) :
    productPair Φ' h h' a' b' ≫
        Φ'.map (h.trans h') (pairMap F h h' f f') (pairMap G h h' g g') ≫
          (e.iso (h.trans h') _ _).hom =
      pairMap H h h' u v ≫ (H.app i l (h.trans h')).map (productPair Φ h h' a b) := by
  unfold productPair pairMap
  rw [← Φ'.map_comp, Category.assoc, Category.assoc,
    ← reassoc_of% (Φ'.interchange_naturality h h' f g f' g'),
    e.iso_comp, C'.mulHom_comp_assoc, C'.mulHom_comp_assoc, Category.assoc a', Category.assoc b',
    w, w', ← C'.mulHom_comp_assoc, Functor.map_comp]
  simp only [Category.assoc]
  rw [H.μ_naturality_assoc]

end Pair

variable {Q : Type} [Preorder Q]

namespace CentredProductHom

variable {A A' AA C C' CC : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory AA.Obj] [BraidedCategory AA.Obj] [MonoidalPreadditive AA.Obj]
  [MonoidalLinear k AA.Obj] [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [BraidedCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C'.Obj] [BraidedCategory C'.Obj] [MonoidalPreadditive C'.Obj]
  [MonoidalLinear k C'.Obj] [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory CC.Obj] [BraidedCategory CC.Obj] [MonoidalPreadditive CC.Obj]
  [MonoidalLinear k CC.Obj] [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {T : A.Obj × A'.Obj ⥤ AA.Obj} [T.Monoidal] {U : C.Obj × C'.Obj ⥤ CC.Obj} [U.Monoidal]
  {M N : CentredCollage k Q A.Obj C.Obj} {M' N' : CentredCollage k Q A'.Obj C'.Obj}
  {MM NN : CentredCollage k Q AA.Obj CC.Obj}
  {Φ : CentredProduct T U M M' MM} {Ψ : CentredProduct T U N N' NN}
  {F : CentredCollage.Hom M N} {F' : CentredCollage.Hom M' N'} {FF : CentredCollage.Hom MM NN}
  (e : CentredProductHom Φ Ψ F F' FF)

/-- The comparisons of the product on a row. -/
def rowIso (p q : Q) (g : p ≤ q) : ∀ {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) (Y : (M'.row p q g).Cell i j h),
    ((Ψ.rowFunctor p q g i j h).obj (((F.rowHom p q g).app i j h).obj X)).obj
        (((F'.rowHom p q g).app i j h).obj Y) ≅
      ((FF.rowHom p q g).app i j h).obj (((Φ.rowFunctor p q g i j h).obj X).obj Y) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun _ _ ↦ Iso.refl _
  | 0, 1, _ => fun X Y ↦ (e.hom.iso g X Y :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => fun _ _ ↦ Iso.refl _

variable (hT : IsCocontinuousBilinear k (Functor.curry.obj T))
  (hU : IsCocontinuousBilinear k (Functor.curry.obj U))

/-- A product of morphisms of centred collages is one on every row. -/
def rowProductHom (p q : Q) (g : p ≤ q) :
    CollageProductHom (Φ.rowProduct hT hU p q g) (Ψ.rowProduct hT hU p q g) (F.rowHom p q g)
      (F'.rowHom p q g) (FF.rowHom p q g) where
  iso h X Y := e.rowIso p q g h X Y
  iso_naturality {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun {_ _} _ {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    · exact fun {_ _} f {_ _} f' ↦ e.hom.iso_naturality g f f'
    · exact fun {_ _} _ {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  iso_comp {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · intro (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj)
      change Functor.LaxMonoidal.μ T (X, Y) (X', Y') ≫
          bimap (Functor.curry.obj T) (𝟙 (X ⊗ X')) (𝟙 (Y ⊗ Y')) ≫ 𝟙 _ =
        (𝟙 (T.obj (X, Y)) ▷ T.obj (X', Y') ≫ T.obj (X, Y) ◁ 𝟙 (T.obj (X', Y'))) ≫ 𝟙 _ ≫
          Functor.LaxMonoidal.μ T (X, Y) (X', Y')
      rw [TensModel.bimap_id]
      simp
    · intro (a : A.Obj) (a' : A'.Obj) (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g)
      refine (productPair_pairMap e.hom le_rfl g (e.left p a a') (b := 𝟙 _) (b' := 𝟙 _)
        (f' := 𝟙 _) (g' := 𝟙 _) (v := (e.hom.iso g X Y).hom) (by simp [Ψ.product.map_id])).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ _) ?_
      change _ = NN.collage.mulHom le_rfl g ((NN.left.obj p).map (𝟙 (T.obj (a, a'))))
          (e.hom.iso g X Y).hom ≫
        pairMap FF.hom le_rfl g (FF.left.iso p (T.obj (a, a'))).hom (𝟙 _)
      simp [pairMap, NN.collage.mulHom_comp_assoc]
    · intro (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g) (c : C.Obj) (c' : C'.Obj)
      refine (productPair_pairMap e.hom g le_rfl (X₁ := X) (X₂ := Y) (a := 𝟙 _) (a' := 𝟙 _)
        (f := 𝟙 _) (g := 𝟙 _) (u := (e.hom.iso g X Y).hom) (by simp [Ψ.product.map_id])
        (e.right q c c')).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ _) ?_
      change _ = NN.collage.mulHom g le_rfl (e.hom.iso g X Y).hom
          ((NN.right.obj q).map (𝟙 (U.obj (c, c')))) ≫
        pairMap FF.hom g le_rfl (𝟙 _) (FF.right.iso q (U.obj (c, c'))).hom
      simp [pairMap, NN.collage.mulHom_comp_assoc]
    · intro (X : C.Obj) (Y : C'.Obj) (X' : C.Obj) (Y' : C'.Obj)
      change Functor.LaxMonoidal.μ U (X, Y) (X', Y') ≫
          bimap (Functor.curry.obj U) (𝟙 (X ⊗ X')) (𝟙 (Y ⊗ Y')) ≫ 𝟙 _ =
        (𝟙 (U.obj (X, Y)) ▷ U.obj (X', Y') ≫ U.obj (X, Y) ◁ 𝟙 (U.obj (X', Y'))) ≫ 𝟙 _ ≫
          Functor.LaxMonoidal.μ U (X, Y) (X', Y')
      rw [TensModel.bimap_id]
      simp
  iso_unit i := by
    fin_cases i
    · change Functor.LaxMonoidal.ε T ≫
          bimap (Functor.curry.obj T) (𝟙 (𝟙_ A.Obj)) (𝟙 (𝟙_ A'.Obj)) ≫ 𝟙 _ =
        𝟙 _ ≫ Functor.LaxMonoidal.ε T
      rw [TensModel.bimap_id]
      simp
    · change Functor.LaxMonoidal.ε U ≫
          bimap (Functor.curry.obj U) (𝟙 (𝟙_ C.Obj)) (𝟙 (𝟙_ C'.Obj)) ≫ 𝟙 _ =
        𝟙 _ ≫ Functor.LaxMonoidal.ε U
      rw [TensModel.bimap_id]
      simp

variable {G : CentredCollage.Hom M N} {G' : CentredCollage.Hom M' N'}
  {GG : CentredCollage.Hom MM NN} (e' : CentredProductHom Φ Ψ G G' GG)

/-- Icons that commute with the comparisons of the products of collages commute with those of
every row. -/
theorem rowIso_comm (η : F ⟶ G) (η' : F' ⟶ G') (ζ : FF ⟶ GG)
    (hζ : ∀ {p q : Q} (g : p ≤ q) (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g),
      (e.hom.iso g X Y).hom ≫ (ζ.icon.app p q g).app (Φ.product.obj g X Y) =
        Ψ.product.map g ((η.icon.app p q g).app X) ((η'.icon.app p q g).app Y) ≫
          (e'.hom.iso g X Y).hom)
    (p q : Q) (g : p ≤ q) {i j : Fin 2} (h : i ≤ j) (X : (M.row p q g).Cell i j h)
    (Y : (M'.row p q g).Cell i j h) :
    (e.rowIso p q g h X Y).hom ≫
        ((CentredCollage.Hom.rowIcon p q g ζ).app i j h).app
          ((Φ.rowProduct hT hU p q g).obj h X Y) =
      (Ψ.rowProduct hT hU p q g).map h (((CentredCollage.Hom.rowIcon p q g η).app i j h).app X)
          (((CentredCollage.Hom.rowIcon p q g η').app i j h).app Y) ≫
        (e'.rowIso p q g h X Y).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · change A.Obj at X
    change A'.Obj at Y
    change 𝟙 (T.obj (X, Y)) ≫ 𝟙 (T.obj (X, Y)) =
      bimap (Functor.curry.obj T) (𝟙 X) (𝟙 Y) ≫ 𝟙 _
    rw [TensModel.bimap_id]
    rfl
  · exact hζ g X Y
  · change C.Obj at X
    change C'.Obj at Y
    change 𝟙 (U.obj (X, Y)) ≫ 𝟙 (U.obj (X, Y)) =
      bimap (Functor.curry.obj U) (𝟙 X) (𝟙 Y) ≫ 𝟙 _
    rw [TensModel.bimap_id]
    rfl

end CentredProductHom

end BraidedDualizability.BrTensModel

end
