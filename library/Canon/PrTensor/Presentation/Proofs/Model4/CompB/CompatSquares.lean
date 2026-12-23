import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.HomSquare

/-!
# Morphisms of central systems as squares

The comparisons of a morphism of central systems turn its equations into squares: the tensor and
unit constraints and the crossings of the target lie over those of the source, and an icon which
fixes the images commutes with the comparisons of composites.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.liesOver_μ`: tensor constraints.
* `BraidedDualizability.BrTensModel.CentralSystem.Compat.liesOver_cross`: crossings.
* `BraidedDualizability.BrTensModel.LiesOver.icon_pairMap`: icons and comparisons of composites.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' : Collage k Q}

namespace CentralSystem.Compat

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} {F : CollageHom B B'} {S : CentralSystem B A br}
  {S' : CentralSystem B' A br} (c : Compat F S S')

/-- The image of a map of `A` lies over its image. -/
theorem liesOver_map (q : Q) {a b : A} (f : a ⟶ b) :
    LiesOver F (c.iso q a).hom (c.iso q b).hom ((S'.obj q).map f) ((S.obj q).map f) :=
  c.naturality q f

/-- The tensor constraint of the target lies over that of the source. -/
theorem liesOver_μ (q : Q) (a a' : A) :
    LiesOver F (pairMap F le_rfl le_rfl (c.iso q a).hom (c.iso q a').hom) (c.iso q (a ⊗ a')).hom
      (S'.μ q a a').hom (S.μ q a a').hom := by
  unfold LiesOver pairMap
  rw [Category.assoc]
  exact (c.iso_μ q a a').symm

/-- The unit constraint of the target lies over that of the source. -/
theorem liesOver_ε (q : Q) :
    LiesOver F (F.ε q).hom (c.iso q (𝟙_ A)).hom (S'.ε q).hom (S.ε q).hom :=
  c.iso_ε q

/-- The crossing of the target lies over that of the source, at the image of a cell. -/
theorem liesOver_cross {p q : Q} (g : p ≤ q) (a : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (pairMap F le_rfl g (c.iso p a).hom x) (pairMap F g le_rfl x (c.iso q a).hom)
      (S'.cross g a X').hom (S.cross g a X).hom := by
  unfold LiesOver pairMap
  have hx : (S'.cross g a X').hom ≫ B'.mulRight g le_rfl x ((S'.obj q).obj a) =
      B'.mulLeft le_rfl g ((S'.obj p).obj a) x ≫ (S'.cross g a ((F.app p q g).obj X)).hom :=
    (S'.cross_naturality_right g a x).symm
  have e₁ : B'.mulHom g le_rfl x (c.iso q a).hom =
      B'.mulRight g le_rfl x ((S'.obj q).obj a) ≫
        B'.mulLeft g le_rfl ((F.app p q g).obj X) (c.iso q a).hom := rfl
  have e₂ : B'.mulHom le_rfl g (c.iso p a).hom x =
      B'.mulLeft le_rfl g ((S'.obj p).obj a) x ≫
        B'.mulRight le_rfl g (c.iso p a).hom ((F.app p q g).obj X) :=
    (B'.exchange le_rfl g (c.iso p a).hom x).symm
  rw [e₁, e₂, Category.assoc, reassoc_of% hx, Category.assoc, Category.assoc, c.iso_cross]

end CentralSystem.Compat

/-- The comparison of a composite with an icon applied to both factors. -/
theorem LiesOver.icon_pairMap {F G : CollageHom B B'} (η : F ⟶ G) {i j l : Q} {h : i ≤ j}
    {h' : j ≤ l} {X : B.Cell i j h} {Y : B.Cell j l h'} {X' : B'.Cell i j h}
    {Y' : B'.Cell j l h'} (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (F.app j l h').obj Y) :
    pairMap F h h' a b ≫ (η.app i l (h.trans h')).app (B.mul h h' X Y) =
      pairMap G h h' (a ≫ (η.app i j h).app X) (b ≫ (η.app j l h').app Y) := by
  unfold pairMap
  rw [Category.assoc, η.μ_comm, ← B'.mulHom_comp, Category.assoc]
  unfold Collage.mulHom
  simp only [Category.assoc]

end BraidedDualizability.BrTensModel

end
