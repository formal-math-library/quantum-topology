import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompatSquares

/-!
# A morphism of central systems on the actions of the images

A morphism of central systems makes the functor of a morphism of collages on a cell linear for
the actions of the images of the acting category at the two points of the cell. The laws of these
comparisons are squares over the morphism of collages.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.actLeft`, `actRight`: the comparisons.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.liesOver_actLeft_actLeft`: the left
  comparison respects associativity, and likewise on the right and between the two sides.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' : Collage k Q}
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} {F : CollageHom B B'}

/-- The comparison of a composite from isomorphisms of the factors. -/
def pairIso (F : CollageHom B B') {i j l : Q} (h : i ≤ j) (h' : j ≤ l) {X : B.Cell i j h}
    {Y : B.Cell j l h'} {X' : B'.Cell i j h} {Y' : B'.Cell j l h'}
    (a : X' ≅ (F.app i j h).obj X) (b : Y' ≅ (F.app j l h').obj Y) :
    B'.mul h h' X' Y' ≅ (F.app i l (h.trans h')).obj (B.mul h h' X Y) :=
  B'.mulIso h h' a b ≪≫ F.μ h h' X Y

theorem pairIso_hom (F : CollageHom B B') {i j l : Q} (h : i ≤ j) (h' : j ≤ l) {X : B.Cell i j h}
    {Y : B.Cell j l h'} {X' : B'.Cell i j h} {Y' : B'.Cell j l h'}
    (a : X' ≅ (F.app i j h).obj X) (b : Y' ≅ (F.app j l h').obj Y) :
    (pairIso F h h' a b).hom = pairMap F h h' a.hom b.hom :=
  rfl

namespace CentralSystem.Compat

variable {S : CentralSystem B A br} {S' : CentralSystem B' A br} (c : Compat F S S') {p q : Q}
  (g : p ≤ q)

/-- The comparison of the left action of the images on a cell. -/
def actLeft (a : A) (X : B.Cell p q g) :
    B'.mul le_rfl g ((S'.obj p).obj a) ((F.app p q g).obj X) ≅
      (F.app p q g).obj (B.mul le_rfl g ((S.obj p).obj a) X) :=
  pairIso F le_rfl g (c.iso p a) (Iso.refl _)

/-- The comparison of the right action of the images on a cell. -/
def actRight (X : B.Cell p q g) (a : A) :
    B'.mul g le_rfl ((F.app p q g).obj X) ((S'.obj q).obj a) ≅
      (F.app p q g).obj (B.mul g le_rfl X ((S.obj q).obj a)) :=
  pairIso F g le_rfl (Iso.refl _) (c.iso q a)

/-- The left comparison is natural in the acting object. -/
theorem actLeft_naturality_left {a b : A} (f : a ⟶ b) (X : B.Cell p q g) :
    B'.mulRight le_rfl g ((S'.obj p).map f) ((F.app p q g).obj X) ≫ (c.actLeft g b X).hom =
      (c.actLeft g a X).hom ≫ (F.app p q g).map (B.mulRight le_rfl g ((S.obj p).map f) X) :=
  ((c.liesOver_map p f).mulRight (𝟙 _)).eq

/-- The left comparison is natural in the cell. -/
theorem actLeft_naturality_right (a : A) {X Y : B.Cell p q g} (f : X ⟶ Y) :
    B'.mulLeft le_rfl g ((S'.obj p).obj a) ((F.app p q g).map f) ≫ (c.actLeft g a Y).hom =
      (c.actLeft g a X).hom ≫ (F.app p q g).map (B.mulLeft le_rfl g ((S.obj p).obj a) f) :=
  (LiesOver.mulLeft (F := F) (c.iso p a).hom (a₂ := 𝟙 _) (b₂ := 𝟙 _)
    (g' := (F.app p q g).map f) (g := f) (by simp [LiesOver])).eq

/-- The right comparison is natural in the acting object. -/
theorem actRight_naturality_right (X : B.Cell p q g) {a b : A} (f : a ⟶ b) :
    B'.mulLeft g le_rfl ((F.app p q g).obj X) ((S'.obj q).map f) ≫ (c.actRight g X b).hom =
      (c.actRight g X a).hom ≫ (F.app p q g).map (B.mulLeft g le_rfl X ((S.obj q).map f)) :=
  ((c.liesOver_map q f).mulLeft (h := g) (𝟙 _)).eq

/-- The right comparison is natural in the cell. -/
theorem actRight_naturality_left {X Y : B.Cell p q g} (f : X ⟶ Y) (a : A) :
    B'.mulRight g le_rfl ((F.app p q g).map f) ((S'.obj q).obj a) ≫ (c.actRight g Y a).hom =
      (c.actRight g X a).hom ≫ (F.app p q g).map (B.mulRight g le_rfl f ((S.obj q).obj a)) :=
  (LiesOver.mulRight (F := F) (c.iso q a).hom (a₁ := 𝟙 _) (b₁ := 𝟙 _)
    (f' := (F.app p q g).map f) (f := f) (by simp [LiesOver])).eq

/-- The left comparison respects associativity of the action. -/
theorem liesOver_actLeft_actLeft (a a' : A) (X : B.Cell p q g) :
    LiesOver F (c.actLeft g (a ⊗ a') X).hom
      (pairMap F le_rfl g (c.iso p a).hom (c.actLeft g a' X).hom)
      (B'.mulRight le_rfl g (S'.μ p a a').inv ((F.app p q g).obj X) ≫
        (B'.assoc le_rfl le_rfl g _ _ _).hom)
      (B.mulRight le_rfl g (S.μ p a a').inv X ≫ (B.assoc le_rfl le_rfl g _ _ _).hom) :=
  ((c.liesOver_μ p a a').symm.mulRight (𝟙 _)).comp (LiesOver.assoc _ _ _)

/-- The left comparison respects the unit of the action. -/
theorem liesOver_actLeft_unit (X : B.Cell p q g) :
    LiesOver F (c.actLeft g (𝟙_ A) X).hom (𝟙 _)
      (B'.mulRight le_rfl g (S'.ε p).inv ((F.app p q g).obj X) ≫
        (B'.lu g ((F.app p q g).obj X)).hom)
      (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom) :=
  ((c.liesOver_ε p).symm.mulRight (𝟙 _)).comp (LiesOver.leftUnitor _)

/-- The right comparison respects associativity of the action. -/
theorem liesOver_actRight_actRight (X : B.Cell p q g) (a a' : A) :
    LiesOver F (c.actRight g X (a ⊗ a')).hom
      (pairMap F g le_rfl (c.actRight g X a).hom (c.iso q a').hom)
      (B'.mulLeft g le_rfl ((F.app p q g).obj X) (S'.μ q a a').inv ≫
        (B'.assoc g le_rfl le_rfl _ _ _).inv)
      (B.mulLeft g le_rfl X (S.μ q a a').inv ≫ (B.assoc g le_rfl le_rfl _ _ _).inv) :=
  ((c.liesOver_μ q a a').symm.mulLeft (𝟙 _)).comp (LiesOver.assoc _ _ _).symm

/-- The right comparison respects the unit of the action. -/
theorem liesOver_actRight_unit (X : B.Cell p q g) :
    LiesOver F (c.actRight g X (𝟙_ A)).hom (𝟙 _)
      (B'.mulLeft g le_rfl ((F.app p q g).obj X) (S'.ε q).inv ≫
        (B'.ru g ((F.app p q g).obj X)).hom)
      (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom) :=
  ((c.liesOver_ε q).symm.mulLeft (𝟙 _)).comp (LiesOver.rightUnitor _)

section Middle

variable {A' : Type (u + 1)} [Category.{u} A'] [MonoidalCategory A'] [Preadditive A']
  [Linear k A'] {br' : ∀ a a' : A', a ⊗ a' ≅ a' ⊗ a} {T : CentralSystem B A' br'}
  {T' : CentralSystem B' A' br'} (d : Compat F T T')

/-- The two comparisons commute with the middle associator. -/
theorem liesOver_actLeft_actRight (a : A) (X : B.Cell p q g) (b : A') :
    LiesOver F (pairMap F g le_rfl (c.actLeft g a X).hom (d.iso q b).hom)
      (pairMap F le_rfl g (c.iso p a).hom (d.actRight g X b).hom)
      (B'.assoc le_rfl g le_rfl _ _ _).hom (B.assoc le_rfl g le_rfl _ _ _).hom :=
  LiesOver.assoc _ _ _

end Middle

end CentralSystem.Compat

/-- An icon that fixes the images commutes with the left comparisons. -/
theorem CentralSystem.Compat.icon_actLeft {G : CollageHom B B'} {S : CentralSystem B A br}
    {S' : CentralSystem B' A br} (c : Compat F S S') (c' : Compat G S S') (η : F ⟶ G) {p q : Q}
    (g : p ≤ q) (a : A) (X : B.Cell p q g)
    (e : (c.iso p a).hom ≫ (η.app p p le_rfl).app ((S.obj p).obj a) = (c'.iso p a).hom) :
    (c.actLeft g a X).hom ≫ (η.app p q g).app (B.mul le_rfl g ((S.obj p).obj a) X) =
      B'.mulLeft le_rfl g ((S'.obj p).obj a) ((η.app p q g).app X) ≫ (c'.actLeft g a X).hom := by
  refine (LiesOver.icon_pairMap η (c.iso p a).hom (𝟙 _)).trans ?_
  rw [e, Category.id_comp, actLeft, pairIso_hom, Iso.refl_hom]
  unfold pairMap
  rw [← B'.mulHom_id_left, B'.mulHom_comp_assoc, Category.id_comp, Category.comp_id]

/-- An icon that fixes the images commutes with the right comparisons. -/
theorem CentralSystem.Compat.icon_actRight {G : CollageHom B B'} {S : CentralSystem B A br}
    {S' : CentralSystem B' A br} (c : Compat F S S') (c' : Compat G S S') (η : F ⟶ G) {p q : Q}
    (g : p ≤ q) (X : B.Cell p q g) (a : A)
    (e : (c.iso q a).hom ≫ (η.app q q le_rfl).app ((S.obj q).obj a) = (c'.iso q a).hom) :
    (c.actRight g X a).hom ≫ (η.app p q g).app (B.mul g le_rfl X ((S.obj q).obj a)) =
      B'.mulRight g le_rfl ((η.app p q g).app X) ((S'.obj q).obj a) ≫
        (c'.actRight g X a).hom := by
  refine (LiesOver.icon_pairMap η (𝟙 _) (c.iso q a).hom).trans ?_
  rw [e, Category.id_comp, actRight, pairIso_hom, Iso.refl_hom]
  unfold pairMap
  rw [← B'.mulHom_id_right, B'.mulHom_comp_assoc, Category.id_comp, Category.comp_id]

end BraidedDualizability.BrTensModel

end
