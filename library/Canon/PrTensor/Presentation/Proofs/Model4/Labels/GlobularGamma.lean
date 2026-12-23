import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCore

/-!
# The globular part of a diagram over finite pointed sets

The globular simplices of the levels of a diagram of uple spaces over finite pointed sets form a
subdiagram: its level at each finite pointed set is the globular part of that level, and the maps
between the levels are the restrictions.

## Main definitions and results

* `BraidedDualizability.BrTensModel.globularGamma`: the subdiagram.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open scoped CategoryTheory.Prod
open HigherCat

namespace BraidedDualizability.BrTensModel

open Canon (GammaSpace SegalGamma)

variable {n : ℕ} (X : GammaSpace.{u} n)

/-- The maps of the diagram preserve globular simplices. -/
theorem range_ι_comp_map_gamma_le {p q : SegalGamma × (Canon.MultiSimplex n)ᵒᵖ} (g : p ⟶ q) :
    SSet.Subcomplex.range ((globularSubcomplex (X.level p.1.card) p.2).ι ≫ X.map g) ≤
      globularSubcomplex (X.level q.1.card) q.2 := by
  obtain ⟨f, h⟩ := g
  rintro d _ ⟨σ, rfl⟩
  have e : (X.map (f ×ₘ h)).app d σ.1 =
      ((X.levelMap f).app q.2).app d (((X.level p.1.card).map h).app d σ.1) :=
    (congrArg (fun t => (ConcreteCategory.hom (NatTrans.app t d)) σ.1)
      ((congrArg X.map (show f ×ₘ h = (𝟙 p.1 ×ₘ h) ≫ (f ×ₘ 𝟙 q.2) from
        Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)).trans (X.map_comp _ _)))
  exact (congrArg (· ∈ _) e).mpr (range_ι_comp_app_le (X.levelMap f) q.2 d
    ⟨⟨_, range_ι_comp_map_le (X.level p.1.card) h d ⟨σ, rfl⟩⟩, rfl⟩)

/-- The globular part of a diagram. -/
def globularGamma : GammaSpace.{u} n where
  obj p := globularSubcomplex (X.level p.1.card) p.2
  map g := SSet.Subcomplex.lift _ (range_ι_comp_map_gamma_le X g)
  map_id p := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id p) d) σ.1))
  map_comp g h := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp g h) d) σ.1))

end BraidedDualizability.BrTensModel

end
