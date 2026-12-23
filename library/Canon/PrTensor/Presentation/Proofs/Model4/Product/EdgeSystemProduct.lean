import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredProduct

/-!
# Products of central systems on an edge

A product of central systems on an edge is one at each end such that a product of cells of the
edge is crossed by the pair of crossings.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystemProduct.ofEdge`: the product on the edge.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {B B' BB : Collage k (Fin 2)}
  {A A' AA : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  [Category.{u} A'] [MonoidalCategory A'] [Preadditive A'] [Linear k A'] [Category.{u} AA]
  [MonoidalCategory AA] [Preadditive AA] [Linear k AA] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {br' : ∀ a a' : A', a ⊗ a' ≅ a' ⊗ a} {br'' : ∀ a a' : AA, a ⊗ a' ≅ a' ⊗ a}
  {Φ : CollageProduct B B' BB} {T : A × A' ⥤ AA} [T.Monoidal] {S : CentralSystem B A br}
  {S' : CentralSystem B' A' br'} {SS : CentralSystem BB AA br''}

/-- Products of central systems at the two ends of an edge, compatible with the crossings of the
cells of the edge, are one on the edge. -/
def CentralSystemProduct.ofEdge
    (θ₀ : CentralSystemProduct (Φ.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom) T
      (S.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom)
      (S'.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom)
      (SS.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom))
    (θ₁ : CentralSystemProduct (Φ.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom) T
      (S.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom)
      (S'.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom)
      (SS.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom))
    (cross : ∀ (g : (0 : Fin 2) ≤ 1) (a : A) (a' : A') (X : B.Cell 0 1 g) (Y : B'.Cell 0 1 g),
      BB.mulRight le_rfl g (θ₀.iso 0 a a').hom (Φ.obj g X Y) ≫
          (Φ.interchange le_rfl g _ _ X Y).hom ≫
            Φ.map g (S.cross g a X).hom (S'.cross g a' Y).hom =
        (SS.cross g (T.obj (a, a')) (Φ.obj g X Y)).hom ≫
          BB.mulLeft g le_rfl (Φ.obj g X Y) (θ₁.iso 0 a a').hom ≫
            (Φ.interchange g le_rfl X Y _ _).hom) :
    CentralSystemProduct Φ T S S' SS where
  iso
    | 0 => θ₀.iso 0
    | 1 => θ₁.iso 0
  naturality
    | 0 => θ₀.naturality 0
    | 1 => θ₁.naturality 0
  iso_μ
    | 0 => θ₀.iso_μ 0
    | 1 => θ₁.iso_μ 0
  iso_ε
    | 0 => θ₀.iso_ε 0
    | 1 => θ₁.iso_ε 0
  iso_cross {p q} g := match p, q, g with
    | 0, 0, _ => θ₀.iso_cross (le_refl 0)
    | 0, 1, g => cross g
    | 1, 1, _ => θ₁.iso_cross (le_refl 0)
    | 1, 0, g => absurd g (by decide)

end BraidedDualizability.BrTensModel

end
