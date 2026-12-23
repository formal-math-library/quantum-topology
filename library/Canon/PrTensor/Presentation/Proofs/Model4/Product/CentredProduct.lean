import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem

/-!
# Products of centred collages

Let `T` be a monoidal functor of pairs of monoidal categories. A product of central systems along
a product of collages compares, monoidally at each point, the image of `T (a, a')` with the
product of the images of `a` and `a'`, so that the crossing of `T (a, a')` with a product of cells
is the pair of the crossings of `a` and `a'`. A product of centred collages is a product of
collages with one for each of the two braided categories. On one point it is a product of central
algebras, on two a product of centred bimodule categories.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystemProduct`: products of central systems;
* `BraidedDualizability.BrTensModel.CentredProduct`: products of centred collages, and their
  restriction;
* `BraidedDualizability.BrTensModel.CentredProductHom`: products of morphisms of centred collages.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q Q' : Type} [Preorder Q] [Preorder Q']

section System

variable {B B' BB : Collage k Q} {A A' AA : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A'] [Preadditive A']
  [Linear k A'] [Category.{u} AA] [MonoidalCategory AA] [Preadditive AA] [Linear k AA]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} {br' : ∀ a a' : A', a ⊗ a' ≅ a' ⊗ a}
  {br'' : ∀ a a' : AA, a ⊗ a' ≅ a' ⊗ a}

/-- Comparisons that make a central system on the target of a product of collages the product of
central systems on its factors, along a monoidal functor of pairs. -/
structure CentralSystemProduct (Φ : CollageProduct B B' BB) (T : A × A' ⥤ AA) [T.Monoidal]
    (S : CentralSystem B A br) (S' : CentralSystem B' A' br') (SS : CentralSystem BB AA br'') where
  /-- The comparison at a point. -/
  iso : ∀ q (a : A) (a' : A'),
    (SS.obj q).obj (T.obj (a, a')) ≅ Φ.obj le_rfl ((S.obj q).obj a) ((S'.obj q).obj a')
  /-- The comparison is natural. -/
  naturality : ∀ q {a b : A} (f : a ⟶ b) {a' b' : A'} (f' : a' ⟶ b'),
    (SS.obj q).map (T.map (f ×ₘ f')) ≫ (iso q b b').hom =
      (iso q a a').hom ≫ Φ.map le_rfl ((S.obj q).map f) ((S'.obj q).map f')
  /-- The comparison respects the tensor constraints. -/
  iso_μ : ∀ q (a b : A) (a' b' : A'),
    BB.mulHom le_rfl le_rfl (iso q a a').hom (iso q b b').hom ≫
        (Φ.interchange le_rfl le_rfl _ _ _ _).hom ≫
          Φ.map le_rfl (S.μ q a b).hom (S'.μ q a' b').hom =
      (SS.μ q (T.obj (a, a')) (T.obj (b, b'))).hom ≫
        (SS.obj q).map (Functor.LaxMonoidal.μ T (a, a') (b, b')) ≫
          (iso q (a ⊗ b) (a' ⊗ b')).hom
  /-- The comparison respects the unit constraints. -/
  iso_ε : ∀ q,
    (SS.ε q).hom ≫ (SS.obj q).map (Functor.LaxMonoidal.ε T) ≫ (iso q (𝟙_ A) (𝟙_ A')).hom =
      (Φ.unitIso q).hom ≫ Φ.map le_rfl (S.ε q).hom (S'.ε q).hom
  /-- A product of cells is crossed by the pair of crossings. -/
  iso_cross : ∀ {p q : Q} (g : p ≤ q) (a : A) (a' : A') (X : B.Cell p q g) (Y : B'.Cell p q g),
    BB.mulRight le_rfl g (iso p a a').hom (Φ.obj g X Y) ≫
        (Φ.interchange le_rfl g _ _ X Y).hom ≫
          Φ.map g (S.cross g a X).hom (S'.cross g a' Y).hom =
      (SS.cross g (T.obj (a, a')) (Φ.obj g X Y)).hom ≫
        BB.mulLeft g le_rfl (Φ.obj g X Y) (iso q a a').hom ≫
          (Φ.interchange g le_rfl X Y _ _).hom

namespace CentralSystemProduct

variable {Φ : CollageProduct B B' BB} {T : A × A' ⥤ AA} [T.Monoidal] {S : CentralSystem B A br}
  {S' : CentralSystem B' A' br'} {SS : CentralSystem BB AA br''}

/-- Restriction of a product of central systems along a monotone map of points. -/
def restrict (θ : CentralSystemProduct Φ T S S' SS) (f : Q' →o Q) :
    CentralSystemProduct (Φ.restrict f) T (S.restrict f) (S'.restrict f) (SS.restrict f) where
  iso q := θ.iso (f q)
  naturality q := θ.naturality (f q)
  iso_μ q := θ.iso_μ (f q)
  iso_ε q := θ.iso_ε (f q)
  iso_cross g := θ.iso_cross (f.monotone g)

end CentralSystemProduct

end System

section Centred

variable {A A' AA C C' CC : Type (u + 1)}
  [Category.{u} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A] [Linear k A]
  [Category.{u} A'] [MonoidalCategory A'] [BraidedCategory A'] [Preadditive A'] [Linear k A']
  [Category.{u} AA] [MonoidalCategory AA] [BraidedCategory AA] [Preadditive AA] [Linear k AA]
  [Category.{u} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
  [Category.{u} C'] [MonoidalCategory C'] [BraidedCategory C'] [Preadditive C'] [Linear k C']
  [Category.{u} CC] [MonoidalCategory CC] [BraidedCategory CC] [Preadditive CC] [Linear k CC]

/-- A presentation of the centred collage `MM` as the product of `M` and `M'`, along monoidal
functors of pairs of the categories acting on the left and of those acting on the right. -/
structure CentredProduct (T : A × A' ⥤ AA) [T.Monoidal] (U : C × C' ⥤ CC) [U.Monoidal]
    (M : CentredCollage k Q A C) (M' : CentredCollage k Q A' C')
    (MM : CentredCollage k Q AA CC) where
  /-- The product of the collages. -/
  product : CollageProduct M.collage M'.collage MM.collage
  /-- The product of the systems of the first categories. -/
  left : CentralSystemProduct product T M.left M'.left MM.left
  /-- The product of the systems of the second categories. -/
  right : CentralSystemProduct product U M.right M'.right MM.right

variable {T : A × A' ⥤ AA} [T.Monoidal] {U : C × C' ⥤ CC} [U.Monoidal]
  {M N : CentredCollage k Q A C} {M' N' : CentredCollage k Q A' C'}
  {MM NN : CentredCollage k Q AA CC}

/-- Restriction of a product of centred collages along a monotone map of points. -/
def CentredProduct.restrict (Φ : CentredProduct T U M M' MM) (f : Q' →o Q) :
    CentredProduct T U (M.restrict f) (M'.restrict f) (MM.restrict f) where
  product := Φ.product.restrict f
  left := Φ.left.restrict f
  right := Φ.right.restrict f

/-- A morphism of centred collages is a product of two along products of centred collages: it is
one of collages, and the comparisons at the images of the acting categories agree. -/
structure CentredProductHom (Φ : CentredProduct T U M M' MM) (Ψ : CentredProduct T U N N' NN)
    (F : CentredCollage.Hom M N) (F' : CentredCollage.Hom M' N')
    (FF : CentredCollage.Hom MM NN) where
  /-- The product of the morphisms of collages. -/
  hom : CollageProductHom Φ.product Ψ.product F.hom F'.hom FF.hom
  /-- The comparisons at the images of the first categories agree. -/
  left : ∀ q (a : A) (a' : A'),
    (Ψ.left.iso q a a').hom ≫ Ψ.product.map le_rfl (F.left.iso q a).hom (F'.left.iso q a').hom ≫
        (hom.iso le_rfl ((M.left.obj q).obj a) ((M'.left.obj q).obj a')).hom =
      (FF.left.iso q (T.obj (a, a'))).hom ≫
        (FF.hom.app q q le_rfl).map (Φ.left.iso q a a').hom
  /-- The comparisons at the images of the second categories agree. -/
  right : ∀ q (c : C) (c' : C'),
    (Ψ.right.iso q c c').hom ≫
        Ψ.product.map le_rfl (F.right.iso q c).hom (F'.right.iso q c').hom ≫
        (hom.iso le_rfl ((M.right.obj q).obj c) ((M'.right.obj q).obj c')).hom =
      (FF.right.iso q (U.obj (c, c'))).hom ≫
        (FF.hom.app q q le_rfl).map (Φ.right.iso q c c').hom

end Centred

end BraidedDualizability.BrTensModel

end
