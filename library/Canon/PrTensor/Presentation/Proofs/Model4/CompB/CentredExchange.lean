import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralLaws

/-!
# The exchanges of the two systems of a centred collage commute

Since the images of the two categories centralize each other, an exchange on the left followed by
one on the right agrees with the exchanges in the other order. Exchanges are natural in all their
variables.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.exchange_assoc`: the two exchanges commute.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredCollage

variable {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [BraidedCategory A]
  [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A'] [BraidedCategory A']
  [Preadditive A'] [Linear k A'] (M : CentredCollage k Q A A') {p q r : Q} (g : p ≤ q)
  (g' : q ≤ r)

/-- The crossings of the two systems at a pair of images are inverse to each other. -/
theorem cross_right_inv (q : Q) (a : A) (b : A') :
    (M.right.cross (le_refl q) b ((M.left.obj q).obj a)).inv =
      (M.left.cross (le_refl q) a ((M.right.obj q).obj b)).hom := by
  rw [← Category.comp_id (M.left.cross _ a _).hom,
    ← Iso.hom_inv_id (M.right.cross (le_refl q) b ((M.left.obj q).obj a))]
  rw [← Category.assoc, M.centralize, Category.id_comp]

/-- Exchanges on the left commute with exchanges on the right. -/
theorem exchange_assoc (a b : A) (c d : A') (X : M.collage.Cell p q g)
    (Y : M.collage.Cell q r g') :
    M.collage.mulRight (g.trans g') le_rfl (M.left.leftExchange g g' a b X Y).hom
          ((M.right.obj r).obj (c ⊗ d)) ≫
        (M.right.rightExchange g g' (M.collage.mul le_rfl g ((M.left.obj p).obj a) X)
          (M.collage.mul le_rfl g' ((M.left.obj q).obj b) Y) c d).hom ≫
          M.collage.mulHom g g'
            (M.collage.assoc le_rfl g le_rfl ((M.left.obj p).obj a) X
              ((M.right.obj q).obj c)).hom
            (M.collage.assoc le_rfl g' le_rfl ((M.left.obj q).obj b) Y
              ((M.right.obj r).obj d)).hom =
      (M.collage.assoc le_rfl (g.trans g') le_rfl ((M.left.obj p).obj (a ⊗ b))
          (M.collage.mul g g' X Y) ((M.right.obj r).obj (c ⊗ d))).hom ≫
        M.collage.mulLeft le_rfl (g.trans g') ((M.left.obj p).obj (a ⊗ b))
            (M.right.rightExchange g g' X Y c d).hom ≫
          (M.left.leftExchange g g' a b (M.collage.mul g le_rfl X ((M.right.obj q).obj c))
            (M.collage.mul g' le_rfl Y ((M.right.obj r).obj d))).hom := by
  rw [M.left.leftExchange_hom, M.left.leftExchange_hom, M.right.rightExchange_hom,
    M.right.rightExchange_hom, M.right.cross_comp_inv le_rfl g', M.left.cross_comp g le_rfl,
    M.cross_right_inv]
  exact middle_assoc_mixed (B := CollagePoints M.collage) (m := cellArrow X) (n := cellArrow Y)
    (w := cellArrow ((M.left.obj q).obj b)) (y := cellArrow ((M.right.obj q).obj c))
    (M.left.μArrow p a b) (M.right.μArrow r c d) (M.left.cross g b X).hom
    (M.right.cross g' c Y).inv (M.left.cross le_rfl b ((M.right.obj q).obj c)).hom

end CentredCollage

end BraidedDualizability.BrTensModel

end
