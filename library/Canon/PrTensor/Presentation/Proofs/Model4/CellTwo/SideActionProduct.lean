import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionCentral

/-!
# Actions from products with a constant collage

A product of a collage with the constant collage of a coded braided tensor category, with values
in that collage, is an action as soon as the unit acts trivially, compatibly with composition and
units.

## Main definitions

* `BraidedDualizability.BrTensModel.SideAction.ofProduct`: the action of such a product.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {B : Collage k Q} (Ψ : CollageProduct ((braidedPlane A Q).col 0 0 le_rfl) B B)
  (j : ∀ {p q : Q} (g : p ≤ q), (Ψ.functor p q g).obj (𝟙_ A.Obj) ≅ 𝟭 _)
  (hj : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : B.Cell p q g) (n : B.Cell q r g'),
    (Ψ.interchange g g' (𝟙_ A.Obj) m (𝟙_ A.Obj) n).hom ≫
        Ψ.map (g.trans g') (λ_ (𝟙_ A.Obj)).hom (𝟙 (B.mul g g' m n)) ≫
          (j (g.trans g')).hom.app (B.mul g g' m n) =
      B.mulHom g g' ((j g).hom.app m) ((j g').hom.app n))
  (hu : ∀ p, (Ψ.unitIso p).hom = (j (le_refl p)).inv.app (B.unit p))

namespace SideAction

/-- The action of a product with a constant collage in which the unit acts trivially. -/
def ofProduct : SideAction B A.Obj where
  act := Ψ.functor
  Φ g g' x m y n := Ψ.interchange g g' x m y n
  Φ_naturality g g' _ _ f _ _ φ _ _ f' _ _ ψ := by
    rw [tensorHom_def]
    exact Ψ.interchange_naturality g g' f φ f' ψ
  Φ_assoc g g' g'' x m y n z o := Ψ.interchange_assoc g g' g'' x m y n z o
  j g m := (j g).app m
  j_naturality g m m' φ := by
    simp only [bimap, Iso.app_hom, Category.assoc]
    erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, (j g).hom.naturality φ]
    rfl
  Φ_j g g' m n := hj g g' m n
  Φ_lu {p q} g x m := by
    have e := Ψ.interchange_lu g x m
    rw [hu p] at e
    exact e
  Φ_ru {p q} g x m := by
    have e := Ψ.interchange_ru g x m
    rw [hu q] at e
    exact e

end SideAction

end BraidedDualizability.BrTensModel

end
