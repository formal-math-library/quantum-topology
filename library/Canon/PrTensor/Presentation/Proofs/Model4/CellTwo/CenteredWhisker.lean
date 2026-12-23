import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredHomComp

/-!
# Horizontal composites of icons of centred collages

Icons between composable morphisms of centred collages compose horizontally, and the comparison
of composites of centered bimodule functors is natural for this composition.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.hcomp`: horizontal composition of icons.

## Main results

* `BraidedDualizability.BrTensModel.centeredHomComp_whisker`: horizontal composites of
  transformations of centered functors.
-/

noncomputable section

open CategoryTheory MonoidalCategory Bicategory
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace CentredCollage.Hom

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : Type (u + 1)} [Category.{u} A]
  [MonoidalCategory A] [BraidedCategory A] [Preadditive A] [Linear k A] [Category.{u} A']
  [MonoidalCategory A'] [BraidedCategory A'] [Preadditive A'] [Linear k A']
  {M N R : CentredCollage k Q A A'} {F F' : Hom M N} {G G' : Hom N R}

/-- Horizontal composition of icons of centred collages. -/
def hcomp (η : F ⟶ F') (θ : G ⟶ G') : F.comp G ⟶ F'.comp G' where
  icon := CollageHom.hcomp η.icon θ.icon
  left_comm q a := by
    change ((G.left.iso q a).hom ≫ (G.hom.app q q le_rfl).map (F.left.iso q a).hom) ≫
        (θ.icon.app q q le_rfl).app _ ≫ (G'.hom.app q q le_rfl).map _ =
      (G'.left.iso q a).hom ≫ (G'.hom.app q q le_rfl).map (F'.left.iso q a).hom
    rw [Category.assoc, (θ.icon.app q q le_rfl).naturality_assoc,
      reassoc_of% (θ.left_comm q a), ← Functor.map_comp, η.left_comm]
  right_comm q b := by
    change ((G.right.iso q b).hom ≫ (G.hom.app q q le_rfl).map (F.right.iso q b).hom) ≫
        (θ.icon.app q q le_rfl).app _ ≫ (G'.hom.app q q le_rfl).map _ =
      (G'.right.iso q b).hom ≫ (G'.hom.app q q le_rfl).map (F'.right.iso q b).hom
    rw [Category.assoc, (θ.icon.app q q le_rfl).naturality_assoc,
      reassoc_of% (θ.right_comm q b), ← Functor.map_comp, η.right_comm]

end CentredCollage.Hom

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N L : PrTensor.CenteredBimod C D}

/-- The comparison of composites carries the horizontal composite of the icons of two
transformations to the icon of their horizontal composite. -/
theorem centeredHomComp_whisker {f f' : M ⟶ N} {g g' : N ⟶ L} (η : f ⟶ f') (θ : g ⟶ g') :
    (centeredHomComp f g).hom ≫ (centeredHomFunctor M L).map ((η ▷ g) ≫ (f' ◁ θ)) =
      CentredCollage.Hom.hcomp ((centeredHomFunctor M N).map η)
          ((centeredHomFunctor N L).map θ) ≫
        (centeredHomComp f' g').hom :=
  CentredCollage.Hom.hom_ext (centeredHomComp_naturality η θ)

end BraidedDualizability.BrTensModel

end
