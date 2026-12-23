import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneSides
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredPlaneProduct

/-!
# The faces of a product of planes of centred collages

The product of the planes of a product of centred collages is the product of constant planes on
the two sides, and restriction along the preorder restricts the product of centred collages.

## Main results

* `BraidedDualizability.BrTensModel.CentredProduct.toPlaneProduct_source`,
  `BraidedDualizability.BrTensModel.CentredProduct.toPlaneProduct_target`: the sides;
* `BraidedDualizability.BrTensModel.CentredProduct.toPlaneProduct_restrict`: restriction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- Products of equal planes are equal when their rows and their exchanges along `Q` are. -/
theorem PlaneProduct.heq_of_data {P : Type} [Preorder P] {A B C A' B' C' : Plane k P Q}
    {Φ : PlaneProduct A B C} {Ψ : PlaneProduct A' B' C'} (hA : A = A') (hB : B = B') (hC : C = C')
    (hrow : ∀ p q g, HEq (Φ.row p q g) (Ψ.row p q g))
    (hint : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      HEq (Φ.vinterchange g g' h) (Ψ.vinterchange g g' h))
    (hunit : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (Φ.vunitIso p h) (Ψ.vunitIso p h)) :
    HEq Φ Ψ := by
  subst hA hB hC
  obtain ⟨R, I, J⟩ := Φ
  obtain ⟨R', I', J'⟩ := Ψ
  obtain rfl : R = R' := funext fun p ↦ funext fun q ↦ funext fun g ↦ eq_of_heq (hrow p q g)
  exact heq_of_eq (PlaneProduct.ext_of_eq (fun _ _ _ ↦ rfl)
    (fun g g' _ _ h X Y X' Y' ↦ heq_of_eq
      (congrFun (congrFun (congrFun (congrFun (eq_of_heq (hint g g' h)) X) Y) X') Y'))
    hunit)

/-- Products of equal collages are equal when their functors and comparisons are. -/
theorem CollageProduct.heq_of_data {P : Type} [Preorder P] {A B C A' B' C' : Collage k P}
    {Φ : CollageProduct A B C} {Ψ : CollageProduct A' B' C'} (hA : A = A') (hB : B = B')
    (hC : C = C') (hfun : HEq Φ.functor Ψ.functor)
    (hint : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      HEq (Φ.interchange h h') (Ψ.interchange h h'))
    (hunit : HEq Φ.unitIso Ψ.unitIso) : HEq Φ Ψ := by
  subst hA hB hC
  obtain ⟨F, _, _, a, u, _, _, _, _⟩ := Φ
  obtain ⟨G, _, _, b, v, _, _, _, _⟩ := Ψ
  cases eq_of_heq hfun
  obtain rfl : @a = @b := by
    funext i j l h h'
    exact eq_of_heq (hint h h')
  cases eq_of_heq hunit
  rfl

/-- Restriction of a product of collages along the identity changes nothing. -/
theorem CollageProduct.restrict_id_heq {P : Type} [Preorder P] {A B C : Collage k P}
    (Φ : CollageProduct A B C) : HEq (Φ.restrict OrderHom.id) Φ :=
  HEq.rfl

namespace CentredProduct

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
  {M : CentredCollage k Q A.Obj C.Obj} {M' : CentredCollage k Q A'.Obj C'.Obj}
  {MM : CentredCollage k Q AA.Obj CC.Obj}
  (P : CentredProduct T U M M' MM)
  (hTb : TensorCat.IsProdBraided T) (hUb : TensorCat.IsProdBraided U)
  (hT : IsCocontinuousBilinear k (Functor.curry.obj T))
  (hU : IsCocontinuousBilinear k (Functor.curry.obj U))

/-- The product of planes begins at the product of constant planes of the first functor. -/
theorem toPlaneProduct_source :
    HEq ((P.toPlaneProduct hTb hUb hT hU).restrict
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id)
      (braidedPlaneProduct T hTb hT Q) :=
  PlaneProduct.heq_of_data M.toPlane_source M'.toPlane_source MM.toPlane_source
    (fun _ _ _ ↦ CollageProduct.heq_of_data rfl rfl rfl HEq.rfl (fun _ _ ↦ HEq.rfl) HEq.rfl)
    (by intros; exact HEq.rfl) (by intros; exact HEq.rfl)

/-- The product of planes ends at the product of constant planes of the second functor. -/
theorem toPlaneProduct_target :
    HEq ((P.toPlaneProduct hTb hUb hT hU).restrict
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id)
      (braidedPlaneProduct U hUb hU Q) :=
  PlaneProduct.heq_of_data M.toPlane_target M'.toPlane_target MM.toPlane_target
    (fun _ _ _ ↦ CollageProduct.heq_of_data rfl rfl rfl HEq.rfl (fun _ _ ↦ HEq.rfl) HEq.rfl)
    (by intros; exact HEq.rfl) (by intros; exact HEq.rfl)

/-- The products of rows of a restriction are the products of rows. -/
theorem rowProduct_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (p q : Q') (g : p ≤ q) :
    HEq ((P.restrict f).rowProduct hT hU p q g) (P.rowProduct hT hU (f p) (f q) (f.monotone g)) :=
  CollageProduct.heq_of_data (M.row_restrict f p q g) (M'.row_restrict f p q g)
    (MM.row_restrict f p q g) HEq.rfl (fun _ _ ↦ HEq.rfl) HEq.rfl

/-- The product of planes of a restriction is the restriction of the product of planes. -/
theorem toPlaneProduct_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) :
    HEq ((P.restrict f).toPlaneProduct hTb hUb hT hU)
      ((P.toPlaneProduct hTb hUb hT hU).restrict OrderHom.id f) :=
  PlaneProduct.heq_of_data (M.toPlane_restrict f) (M'.toPlane_restrict f) (MM.toPlane_restrict f)
    (fun p q g ↦ (P.rowProduct_restrict hT hU f p q g).trans (CollageProduct.restrict_id_heq
      (P.rowProduct hT hU (f p) (f q) (f.monotone g))).symm)
    (by intros; exact HEq.rfl) (by intros; exact HEq.rfl)

end CentredProduct

end BraidedDualizability.BrTensModel

end
