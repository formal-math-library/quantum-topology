import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem

/-!
# Morphisms of centred collages along isomorphisms of morphisms of collages

A morphism of centred collages moves along an isomorphism of its morphism of collages, and an
isomorphism of morphisms of centred collages is one of morphisms of collages that respects the
comparisons of the images.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.ofIso`: transport of comparison data.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.ofIso`: transport of a morphism.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.isoMk`: isomorphisms of morphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' : Collage k Q}

/-- The component of an isomorphism of morphisms of collages at a cell. -/
def collageIsoApp {F G : CollageHom B B'} (i : F ≅ G) {p q : Q} (g : p ≤ q) (X : B.Cell p q g) :
    (F.app p q g).obj X ≅ (G.app p q g).obj X where
  hom := (i.hom.app p q g).app X
  inv := (i.inv.app p q g).app X
  hom_inv_id := congrArg (fun t : CollageHom.Icon F F ↦ (t.app p q g).app X) i.hom_inv_id
  inv_hom_id := congrArg (fun t : CollageHom.Icon G G ↦ (t.app p q g).app X) i.inv_hom_id

namespace CentralSystem.Compat

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} {F G : CollageHom B B'} {S : CentralSystem B A br}
  {S' : CentralSystem B' A br}

/-- Comparison data move along an isomorphism of morphisms of collages. -/
def ofIso (c : Compat F S S') (i : F ≅ G) : Compat G S S' where
  iso q a := c.iso q a ≪≫ collageIsoApp i le_rfl ((S.obj q).obj a)
  naturality q {a b} f := by
    change _ ≫ (c.iso q b).hom ≫ (i.hom.app q q le_rfl).app _ =
      ((c.iso q a).hom ≫ (i.hom.app q q le_rfl).app _) ≫ _
    rw [reassoc_of% (c.naturality q f), (i.hom.app q q le_rfl).naturality, Category.assoc]
  iso_μ q a a' := by
    change B'.mulHom _ _ ((c.iso q a).hom ≫ (i.hom.app q q le_rfl).app _)
        ((c.iso q a').hom ≫ (i.hom.app q q le_rfl).app _) ≫ _ ≫ _ =
      _ ≫ (c.iso q (a ⊗ a')).hom ≫ (i.hom.app q q le_rfl).app _
    have e := i.hom.μ_comm le_rfl le_rfl ((S.obj q).obj a) ((S.obj q).obj a')
    rw [← B'.mulHom_comp, Category.assoc]
    have e' : B'.mulHom le_rfl le_rfl ((i.hom.app q q le_rfl).app ((S.obj q).obj a))
        ((i.hom.app q q le_rfl).app ((S.obj q).obj a')) ≫ (G.μ le_rfl le_rfl _ _).hom =
          (F.μ le_rfl le_rfl _ _).hom ≫ (i.hom.app q q le_rfl).app _ := by
      rw [e]; exact Category.assoc _ _ _
    rw [reassoc_of% e', ← (i.hom.app q q le_rfl).naturality, reassoc_of% (c.iso_μ q a a')]
  iso_ε q := by
    change _ ≫ (c.iso q _).hom ≫ (i.hom.app q q le_rfl).app _ = _
    rw [reassoc_of% (c.iso_ε q), (i.hom.app q q le_rfl).naturality, ← i.hom.ε_comm q,
      Category.assoc]
  iso_cross {p q} g a X := by
    change B'.mulRight _ _ ((c.iso p a).hom ≫ (i.hom.app p p le_rfl).app _) _ ≫ _ ≫ _ =
      _ ≫ B'.mulLeft _ _ _ ((c.iso q a).hom ≫ (i.hom.app q q le_rfl).app _) ≫ _
    have : IsIso (B'.mulLeft le_rfl g ((S'.obj p).obj a) ((i.hom.app p q g).app X)) :=
      ((B'.comp le_rfl g).obj ((S'.obj p).obj a)).mapIso (collageIsoApp i g X) |>.isIso_hom
    rw [← cancel_epi (B'.mulLeft le_rfl g ((S'.obj p).obj a) ((i.hom.app p q g).app X))]
    have hc := c.iso_cross g a X
    have h₀ := i.hom.μ_comm le_rfl g ((S.obj p).obj a) X
    have h₁ := i.hom.μ_comm g le_rfl X ((S.obj q).obj a)
    have x₀ := B'.exchange le_rfl g ((c.iso p a).hom) ((i.hom.app p q g).app X)
    have x₁ := B'.exchange le_rfl g ((i.hom.app p p le_rfl).app ((S.obj p).obj a))
      ((i.hom.app p q g).app X)
    have x₂ := B'.exchange g le_rfl ((i.hom.app p q g).app X) ((c.iso q a).hom)
    have nat := S'.cross_naturality_right g a ((i.hom.app p q g).app X)
    dsimp [Collage.mulLeft, Collage.mulRight] at hc h₀ h₁ x₀ x₁ x₂ nat ⊢
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% x₀, reassoc_of% x₁, ← reassoc_of% h₀, ← (i.hom.app p q g).naturality,
      reassoc_of% hc, h₁, reassoc_of% nat, ← reassoc_of% x₂]

end CentralSystem.Compat

namespace CentredCollage

variable {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [BraidedCategory A]
  [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A'] [BraidedCategory A']
  [Preadditive A'] [Linear k A'] {M N : CentredCollage k Q A A'}

namespace Hom

/-- A morphism of centred collages moves along an isomorphism of its morphism of collages. -/
def ofIso (F : Hom M N) {G : CollageHom M.collage N.collage} (i : F.hom ≅ G) : Hom M N where
  hom := G
  left := F.left.ofIso i
  right := F.right.ofIso i

/-- An icon whose icon of collages is invertible is an isomorphism. -/
def isoMk {F G : Hom M N} (i : F.hom ≅ G.hom)
    (hl : ∀ q a, (F.left.iso q a).hom ≫ (i.hom.app q q le_rfl).app ((M.left.obj q).obj a) =
      (G.left.iso q a).hom)
    (hr : ∀ q b, (F.right.iso q b).hom ≫ (i.hom.app q q le_rfl).app ((M.right.obj q).obj b) =
      (G.right.iso q b).hom) : F ≅ G where
  hom := { icon := i.hom, left_comm := hl, right_comm := hr }
  inv :=
    { icon := i.inv
      left_comm := fun q a ↦ by
        rw [← hl q a, Category.assoc]
        exact (congrArg (_ ≫ ·) (collageIsoApp i le_rfl _).hom_inv_id).trans (Category.comp_id _)
      right_comm := fun q b ↦ by
        rw [← hr q b, Category.assoc]
        exact (congrArg (_ ≫ ·) (collageIsoApp i le_rfl _).hom_inv_id).trans (Category.comp_id _) }
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

end Hom

end CentredCollage

end BraidedDualizability.BrTensModel

end
