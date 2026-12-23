import Canon.PrTensor.Presentation.Proofs.Model.Level
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided categories acting centrally on a collage

A central system of a braided category `A` on a collage is a monoidal functor from `A` to every
diagonal cell together with crossings, natural isomorphisms moving an object of `A` across a cell
from the functor at its first point to the functor at its last point, multiplicative in both and
equal to the braiding of `A` on the images of `A`. A centred collage has such systems for two
braided categories, the second with its reversed braiding, whose images centralize each other. On
one point it is a central algebra, on two a centred bimodule category between two of them.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem`: central systems.
* `BraidedDualizability.BrTensModel.CentralSystem.Compat`: the data by which a morphism of
  collages respects them.
* `BraidedDualizability.BrTensModel.CentredCollage`: centred collages, with their morphisms and
  icons.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q Q' : Type} [Preorder Q] [Preorder Q']

set_option genSizeOf false in
set_option genInjectivity false in
/-- A central system of a monoidal category `A` on a collage, for a family `br` of isomorphisms
`a ⊗ a' ≅ a' ⊗ a` (the braiding of `A` or its reverse): monoidal functors to the diagonal cells
and crossings of the cells. -/
structure CentralSystem (B : Collage k Q) (A : Type (u + 1)) [Category.{u} A]
    [MonoidalCategory A] [Preadditive A] [Linear k A] (br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a) where
  /-- The functor at a point. -/
  obj : ∀ q : Q, A ⥤ B.Cell q q le_rfl
  /-- It is cocontinuous linear. -/
  cocontinuous : ∀ q, IsCocontinuousLinear k (obj q)
  /-- Its tensor constraint. -/
  μ : ∀ q (a a' : A), B.mul le_rfl le_rfl ((obj q).obj a) ((obj q).obj a') ≅ (obj q).obj (a ⊗ a')
  /-- Its unit constraint. -/
  ε : ∀ q, B.unit q ≅ (obj q).obj (𝟙_ A)
  /-- The tensor constraint is natural in the first variable. -/
  μ_naturality_left : ∀ q {a b : A} (f : a ⟶ b) (a' : A),
    B.mulRight le_rfl le_rfl ((obj q).map f) ((obj q).obj a') ≫ (μ q b a').hom =
      (μ q a a').hom ≫ (obj q).map (f ▷ a')
  /-- The tensor constraint is natural in the second variable. -/
  μ_naturality_right : ∀ q (a : A) {a' b' : A} (f : a' ⟶ b'),
    B.mulLeft le_rfl le_rfl ((obj q).obj a) ((obj q).map f) ≫ (μ q a b').hom =
      (μ q a a').hom ≫ (obj q).map (a ◁ f)
  /-- The tensor constraint is associative. -/
  μ_assoc : ∀ q (a a' a'' : A),
    B.mulRight le_rfl le_rfl (μ q a a').hom ((obj q).obj a'') ≫ (μ q (a ⊗ a') a'').hom ≫
        (obj q).map (α_ a a' a'').hom =
      (B.assoc le_rfl le_rfl le_rfl ((obj q).obj a) ((obj q).obj a') ((obj q).obj a'')).hom ≫
        B.mulLeft le_rfl le_rfl ((obj q).obj a) (μ q a' a'').hom ≫ (μ q a (a' ⊗ a'')).hom
  /-- The constraints are unital on the left. -/
  μ_lu : ∀ q (a : A),
    B.mulRight le_rfl le_rfl (ε q).hom ((obj q).obj a) ≫ (μ q (𝟙_ A) a).hom ≫
        (obj q).map (λ_ a).hom =
      (B.lu le_rfl ((obj q).obj a)).hom
  /-- The constraints are unital on the right. -/
  μ_ru : ∀ q (a : A),
    B.mulLeft le_rfl le_rfl ((obj q).obj a) (ε q).hom ≫ (μ q a (𝟙_ A)).hom ≫
        (obj q).map (ρ_ a).hom =
      (B.ru le_rfl ((obj q).obj a)).hom
  /-- The crossing of an object of `A` and a cell. -/
  cross : ∀ {p q : Q} (g : p ≤ q) (a : A) (X : B.Cell p q g),
    B.mul le_rfl g ((obj p).obj a) X ≅ B.mul g le_rfl X ((obj q).obj a)
  /-- The crossing is natural in the object of `A`. -/
  cross_naturality_left : ∀ {p q : Q} (g : p ≤ q) {a b : A} (f : a ⟶ b) (X : B.Cell p q g),
    B.mulRight le_rfl g ((obj p).map f) X ≫ (cross g b X).hom =
      (cross g a X).hom ≫ B.mulLeft g le_rfl X ((obj q).map f)
  /-- The crossing is natural in the cell. -/
  cross_naturality_right : ∀ {p q : Q} (g : p ≤ q) (a : A) {X Y : B.Cell p q g} (f : X ⟶ Y),
    B.mulLeft le_rfl g ((obj p).obj a) f ≫ (cross g a Y).hom =
      (cross g a X).hom ≫ B.mulRight g le_rfl f ((obj q).obj a)
  /-- A composite of cells is crossed one factor after the other. -/
  cross_comp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (a : A) (X : B.Cell p q g)
    (Y : B.Cell q r g'),
    (cross (g.trans g') a (B.mul g g' X Y)).hom =
      (B.assoc le_rfl g g' ((obj p).obj a) X Y).inv ≫ B.mulRight g g' (cross g a X).hom Y ≫
        (B.assoc g le_rfl g' X ((obj q).obj a) Y).hom ≫ B.mulLeft g g' X (cross g' a Y).hom ≫
          (B.assoc g g' le_rfl X Y ((obj r).obj a)).inv
  /-- A tensor product crosses one factor after the other. -/
  cross_tensor : ∀ {p q : Q} (g : p ≤ q) (a a' : A) (X : B.Cell p q g),
    B.mulRight le_rfl g (μ p a a').hom X ≫ (cross g (a ⊗ a') X).hom =
      (B.assoc le_rfl le_rfl g ((obj p).obj a) ((obj p).obj a') X).hom ≫
        B.mulLeft le_rfl g ((obj p).obj a) (cross g a' X).hom ≫
          (B.assoc le_rfl g le_rfl ((obj p).obj a) X ((obj q).obj a')).inv ≫
            B.mulRight g le_rfl (cross g a X).hom ((obj q).obj a') ≫
              (B.assoc g le_rfl le_rfl X ((obj q).obj a) ((obj q).obj a')).hom ≫
                B.mulLeft g le_rfl X (μ q a a').hom
  /-- Two objects of `A` cross by their braiding. -/
  cross_braiding : ∀ q (a a' : A),
    (cross (le_refl q) a ((obj q).obj a')).hom ≫ (μ q a' a).hom =
      (μ q a a').hom ≫ (obj q).map (br a a').hom

namespace CentralSystem

variable {B B' B'' : Collage k Q} {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}

/-- Restriction of a central system along a monotone map of points. -/
def restrict (S : CentralSystem B A br) (f : Q' →o Q) : CentralSystem (B.restrict f) A br where
  obj q := S.obj (f q)
  cocontinuous q := S.cocontinuous (f q)
  μ q := S.μ (f q)
  ε q := S.ε (f q)
  μ_naturality_left q := S.μ_naturality_left (f q)
  μ_naturality_right q := S.μ_naturality_right (f q)
  μ_assoc q := S.μ_assoc (f q)
  μ_lu q := S.μ_lu (f q)
  μ_ru q := S.μ_ru (f q)
  cross g := S.cross (f.monotone g)
  cross_naturality_left g := S.cross_naturality_left (f.monotone g)
  cross_naturality_right g := S.cross_naturality_right (f.monotone g)
  cross_comp g g' := S.cross_comp (f.monotone g) (f.monotone g')
  cross_tensor g := S.cross_tensor (f.monotone g)
  cross_braiding q := S.cross_braiding (f q)

/-- The data by which a morphism of collages carries one central system to another: monoidal
isomorphisms at the points, compatible with the crossings. -/
@[ext]
structure Compat (F : CollageHom B B') (S : CentralSystem B A br) (S' : CentralSystem B' A br) where
  /-- The comparison at a point. -/
  iso : ∀ q (a : A), (S'.obj q).obj a ≅ (F.app q q le_rfl).obj ((S.obj q).obj a)
  /-- The comparison is natural. -/
  naturality : ∀ q {a b : A} (f : a ⟶ b),
    (S'.obj q).map f ≫ (iso q b).hom = (iso q a).hom ≫ (F.app q q le_rfl).map ((S.obj q).map f)
  /-- The comparison respects the tensor constraints. -/
  iso_μ : ∀ q (a a' : A),
    B'.mulHom le_rfl le_rfl (iso q a).hom (iso q a').hom ≫ (F.μ le_rfl le_rfl _ _).hom ≫
        (F.app q q le_rfl).map (S.μ q a a').hom =
      (S'.μ q a a').hom ≫ (iso q (a ⊗ a')).hom
  /-- The comparison respects the unit constraints. -/
  iso_ε : ∀ q, (S'.ε q).hom ≫ (iso q (𝟙_ A)).hom =
    (F.ε q).hom ≫ (F.app q q le_rfl).map (S.ε q).hom
  /-- The comparison respects the crossings. -/
  iso_cross : ∀ {p q : Q} (g : p ≤ q) (a : A) (X : B.Cell p q g),
    B'.mulRight le_rfl g (iso p a).hom ((F.app p q g).obj X) ≫ (F.μ le_rfl g _ X).hom ≫
        (F.app p q g).map (S.cross g a X).hom =
      (S'.cross g a ((F.app p q g).obj X)).hom ≫
        B'.mulLeft g le_rfl ((F.app p q g).obj X) (iso q a).hom ≫ (F.μ g le_rfl X _).hom

namespace Compat

variable {F : CollageHom B B'} {G : CollageHom B' B''} {S : CentralSystem B A br}
  {S' : CentralSystem B' A br} {S'' : CentralSystem B'' A br}

/-- Restriction of the comparison data. -/
def restrict (c : Compat F S S') (f : Q' →o Q) :
    Compat (F.restrict f) (S.restrict f) (S'.restrict f) where
  iso q := c.iso (f q)
  naturality q := c.naturality (f q)
  iso_μ q := c.iso_μ (f q)
  iso_ε q := c.iso_ε (f q)
  iso_cross g := c.iso_cross (f.monotone g)

/-- The identity morphism respects a central system. -/
def id (S : CentralSystem B A br) : Compat (CollageHom.id B) S S where
  iso _ _ := Iso.refl _
  naturality _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  iso_μ _ _ _ := by simp [CollageHom.id, Collage.mulHom_id]
  iso_ε _ := by simp [CollageHom.id]
  iso_cross _ _ _ := by simp [CollageHom.id, Collage.mulLeft, Collage.mulRight]

/-- The data of a composite of morphisms. -/
def comp (c : Compat F S S') (d : Compat G S' S'') : Compat (F.comp G) S S'' where
  iso q a := d.iso q a ≪≫ (G.app q q le_rfl).mapIso (c.iso q a)
  naturality q a b f := by
    change _ ≫ (d.iso q b).hom ≫ (G.app q q le_rfl).map _ =
      ((d.iso q a).hom ≫ (G.app q q le_rfl).map _) ≫
        (G.app q q le_rfl).map ((F.app q q le_rfl).map _)
    rw [reassoc_of% (d.naturality q f), ← Functor.map_comp, c.naturality, Functor.map_comp,
      Category.assoc]
  iso_μ q a a' := by
    change B''.mulHom _ _ ((d.iso q a).hom ≫ (G.app q q le_rfl).map _)
        ((d.iso q a').hom ≫ (G.app q q le_rfl).map _) ≫
      ((G.μ le_rfl le_rfl _ _).hom ≫ (G.app q q le_rfl).map _) ≫
        (G.app q q le_rfl).map ((F.app q q le_rfl).map _) =
      _ ≫ (d.iso q (a ⊗ a')).hom ≫ (G.app q q le_rfl).map _
    rw [← B''.mulHom_comp, Category.assoc, Category.assoc, G.μ_naturality_assoc,
      ← Functor.map_comp, ← Functor.map_comp, c.iso_μ, Functor.map_comp,
      reassoc_of% (d.iso_μ q a a')]
  iso_ε q := by
    change _ ≫ (d.iso q _).hom ≫ (G.app q q le_rfl).map _ =
      ((G.ε q).hom ≫ (G.app q q le_rfl).map _) ≫
        (G.app q q le_rfl).map ((F.app q q le_rfl).map _)
    rw [reassoc_of% (d.iso_ε q), ← Functor.map_comp, c.iso_ε, Functor.map_comp, Category.assoc]
  iso_cross {p q} g a X := by
    change B''.mulRight _ _ ((d.iso p a).hom ≫ (G.app p p le_rfl).map _) _ ≫
      ((G.μ le_rfl g _ _).hom ≫ (G.app p q g).map _) ≫
        (G.app p q g).map ((F.app p q g).map _) =
      _ ≫ B''.mulLeft _ _ _ ((d.iso q a).hom ≫ (G.app q q le_rfl).map _) ≫
        (G.μ g le_rfl _ _).hom ≫ (G.app p q g).map _
    rw [B''.mulRight_comp, B''.mulLeft_comp]
    simp only [Category.assoc]
    erw [reassoc_of% (G.μ_naturality_left le_rfl g (c.iso p a).hom _),
      reassoc_of% (G.μ_naturality_right g le_rfl _ (c.iso q a).hom)]
    rw [← Functor.map_comp, ← Functor.map_comp, c.iso_cross, Functor.map_comp, Functor.map_comp]
    erw [reassoc_of% (d.iso_cross g a ((F.app p q g).obj X))]
    rfl

end Compat

end CentralSystem

section Centred

variable (k Q) (A A' : Type (u + 1)) [Category.{u} A] [MonoidalCategory A] [BraidedCategory A]
  [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A'] [BraidedCategory A']
  [Preadditive A'] [Linear k A']

/-- A collage with central systems of `A` and of the braiding reverse of `A'` whose images
centralize each other. -/
structure CentredCollage where
  /-- The collage. -/
  collage : Collage k Q
  /-- The system of `A`. -/
  left : CentralSystem collage A (fun a a' ↦ β_ a a')
  /-- The system of `A'` with the reversed braiding. -/
  right : CentralSystem collage A' (fun b b' ↦ (β_ b' b).symm)
  /-- The images centralize each other. -/
  centralize : ∀ q (a : A) (b : A'),
    (left.cross (le_refl q) a ((right.obj q).obj b)).hom ≫
        (right.cross (le_refl q) b ((left.obj q).obj a)).hom = 𝟙 _

namespace CentredCollage

variable {k Q A A'} (M N R : CentredCollage k Q A A')

/-- Restriction of a centred collage along a monotone map of points. -/
def restrict (f : Q' →o Q) : CentredCollage k Q' A A' where
  collage := M.collage.restrict f
  left := M.left.restrict f
  right := M.right.restrict f
  centralize q := M.centralize (f q)

/-- A morphism of centred collages. -/
@[ext]
structure Hom where
  /-- The morphism of collages. -/
  hom : CollageHom M.collage N.collage
  /-- It respects the systems of `A`. -/
  left : CentralSystem.Compat hom M.left N.left
  /-- It respects the systems of `A'`. -/
  right : CentralSystem.Compat hom M.right N.right

namespace Hom

variable {M N R}

/-- The identity morphism. -/
def id (M : CentredCollage k Q A A') : Hom M M where
  hom := CollageHom.id M.collage
  left := CentralSystem.Compat.id M.left
  right := CentralSystem.Compat.id M.right

/-- The composite, the first applied first. -/
def comp (F : Hom M N) (G : Hom N R) : Hom M R where
  hom := F.hom.comp G.hom
  left := F.left.comp G.left
  right := F.right.comp G.right

/-- Restriction along a monotone map of points. -/
def restrict (F : Hom M N) (f : Q' →o Q) : Hom (M.restrict f) (N.restrict f) where
  hom := F.hom.restrict f
  left := F.left.restrict f
  right := F.right.restrict f

/-- An icon between morphisms of centred collages: an icon of collages that fixes the images of
`A` and `A'`. -/
@[ext]
structure Icon (F G : Hom M N) where
  /-- The icon of collages. -/
  icon : F.hom ⟶ G.hom
  /-- It fixes the images of `A`. -/
  left_comm : ∀ q (a : A),
    (F.left.iso q a).hom ≫ (icon.app q q le_rfl).app ((M.left.obj q).obj a) =
      (G.left.iso q a).hom
  /-- It fixes the images of `A'`. -/
  right_comm : ∀ q (b : A'),
    (F.right.iso q b).hom ≫ (icon.app q q le_rfl).app ((M.right.obj q).obj b) =
      (G.right.iso q b).hom

/-- The identity icon of morphisms of central systems. -/
def Icon.id (F : Hom M N) : Icon F F :=
  { icon := 𝟙 F.hom
    left_comm := fun _ _ ↦ Category.comp_id _
    right_comm := fun _ _ ↦ Category.comp_id _ }

/-- The composite of two icons of morphisms of central systems. -/
def Icon.comp {F G H : Hom M N} (η : Icon F G) (θ : Icon G H) : Icon F H :=
  { icon := η.icon ≫ θ.icon
    left_comm := fun q a ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (η.left_comm q a)).trans (θ.left_comm q a))
    right_comm := fun q b ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (η.right_comm q b)).trans (θ.right_comm q b)) }

instance : Category (Hom M N) where
  Hom := Icon
  id := Icon.id
  comp := Icon.comp
  id_comp _ := Icon.ext (Category.id_comp _)
  comp_id _ := Icon.ext (Category.comp_id _)
  assoc _ _ _ := Icon.ext (Category.assoc _ _ _)

/-- Icons are equal if the icons of collages are. -/
theorem hom_ext {F G : Hom M N} {η θ : F ⟶ G} (h : η.icon = θ.icon) : η = θ :=
  Icon.ext h

/-- The restriction of icons, as a functor. -/
def restrictFunctor (f : Q' →o Q) : Hom M N ⥤ Hom (M.restrict f) (N.restrict f) where
  obj F := F.restrict f
  map η :=
    { icon := (CollageHom.restrictFunctor f).map η.icon
      left_comm := fun q ↦ η.left_comm (f q)
      right_comm := fun q ↦ η.right_comm (f q) }

end Hom

end CentredCollage

end Centred

end BraidedDualizability.BrTensModel

end
