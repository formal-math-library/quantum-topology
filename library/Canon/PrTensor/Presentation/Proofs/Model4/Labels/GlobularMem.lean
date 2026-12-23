import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularHom
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictImages

/-!
# Globular cells and their lifts

A simplex of a space of morphisms is globular in the space when it is globular among the morphisms,
and so is a strict triangle that is globular in the slice.  A morphism between images under an
injective map comes from the source when its simplex does.

## Main definitions and results

* `BraidedDualizability.BrTensModel.mem_globular_zeroIndex`, `mem_globular_hom`,
  `mem_globular_triangle`: the criteria.
* `IsDegreewiseInjective.liftMor`: the lift of a morphism.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat Canon Canon.MultiSimplicialSpace

namespace BraidedDualizability.BrTensModel

variable {n : ℕ}

/-- The inclusion of the globular part is injective in every degree. -/
theorem isDegreewiseInjective_globularι (X : MultiSimplicialSpace.{u} n) :
    IsDegreewiseInjective (globularι X) :=
  fun _ _ _ _ e => Subtype.ext e

/-- The slices of an injective map are injective. -/
theorem IsDegreewiseInjective.sliceMap {W Z : MultiSimplicialSpace.{u} (n + 1)} {ι : W ⟶ Z}
    (hι : IsDegreewiseInjective ι) (a : SimplexCategoryᵒᵖ) :
    IsDegreewiseInjective (MultiSimplicialSpace.sliceMap ι a) :=
  fun _ _ => hι _ _

/-- Simplices without a direction of positive degree are globular. -/
theorem mem_globular_zeroIndex {Z : MultiSimplicialSpace.{u} n} {d : SimplexCategoryᵒᵖ}
    (c : (Z.obj (op (zeroIndex n))).obj d) :
    c ∈ (globularSubcomplex Z (op (zeroIndex n))).obj d :=
  fun _ _ f _ => (map_app_map_app Z f _ c).trans
    (congrArg (fun t : _ ⟶ _ => (Z.map t.op).app _ c) (hom_zeroIndex_ext _ _))

variable {X : MultiSimplicialSpace.{u} (n + 1)}

/-- A globular morphism is globular in the space. -/
theorem mem_globular_hom {x y : X.Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    (w : ((Hom x y).obj (op κ)).obj d)
    (h : w ∈ (globularSubcomplex (Hom x y) (op κ)).obj d) :
    w.1 ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋1⦌, κ)))).obj d :=
  mem_globular_of_hom w.2 h

/-- A triangle over three objects that is globular in the slice is globular. -/
theorem mem_globular_triangle {x y z : X.Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    {σ : ((X.slice.obj (op ⦋2⦌)).obj (op κ)).obj d}
    (h₂ : ((faceMap X 2).app (op κ)).app d σ ∈ (homSubcomplex x y κ).obj d)
    (h₀ : ((faceMap X 0).app (op κ)).app d σ ∈ (homSubcomplex y z κ).obj d)
    (h₁ : ((faceMap X 1).app (op κ)).app d σ ∈ (homSubcomplex x z κ).obj d)
    (h : σ ∈ (globularSubcomplex (X.slice.obj (op ⦋2⦌)) (op κ)).obj d) :
    σ ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋2⦌, κ)))).obj d :=
  mem_globular_of_tri (x := x) (y := y) (z := z) ⟨h₂, h₀, h₁⟩
    fun i j f hj => Subtype.ext (h i j f hj)

/-- A morphism between images under an injective map lifts with its simplex. -/
def IsDegreewiseInjective.liftMor {W : MultiSimplicialSpace.{u} (n + 1)} {ι : W ⟶ X}
    (hι : IsDegreewiseInjective ι) {s t : W.Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    (z : ((Hom (s.map ι) (t.map ι)).obj (op κ)).obj d)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op κ)).obj d)
    (e : (ι.app (op ((MultiSimplex.cons n).obj (⦋1⦌, κ)))).app d w = z.1) :
    ((Hom s t).obj (op κ)).obj d :=
  ⟨w, mem_homSubcomplex_of_isDegreewiseInjective hι w ((congrArg (· ∈ _) e).mpr z.2)⟩

end BraidedDualizability.BrTensModel

end
