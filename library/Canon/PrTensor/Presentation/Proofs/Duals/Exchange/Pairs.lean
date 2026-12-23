import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FreeFactor

/-!
# Pairs of functors and generators from two inclusions

The pairs of two composites compose to the pairs of the composites, and the products of two
inclusions into a product of braided tensor categories generate it, in either order.

## Main results

* `BraidedDualizability.BrTensModel.Duals.prodCompRightLeftIso`, `prodCompLeftRightIso`
* `BraidedDualizability.BrTensModel.Duals.isCocontDense_sections`, `isCocontDense_sections_swap`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Composites

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
  (F : C ⥤ C') [F.Monoidal] (G : D ⥤ D') [G.Monoidal]

/-- A functor on the second factor and then one on the first make a pair. -/
noncomputable def prodCompRightLeftIso : (𝟭 C).prod G ⋙ F.prod (𝟭 D') ≅ F.prod G :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A functor on the first factor and then one on the second make a pair. -/
noncomputable def prodCompLeftRightIso : F.prod (𝟭 D) ⋙ (𝟭 C').prod G ≅ F.prod G :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

instance : NatTrans.IsMonoidal (prodCompRightLeftIso F G).hom where
  unit := by
    refine Prod.hom_ext ?_ ?_ <;> simp [prodCompRightLeftIso, Functor.LaxMonoidal.comp_ε]
  tensor x y := by
    refine Prod.hom_ext ?_ ?_ <;> simp [prodCompRightLeftIso, Functor.LaxMonoidal.comp_μ]

instance : NatTrans.IsMonoidal (prodCompLeftRightIso F G).hom where
  unit := by
    refine Prod.hom_ext ?_ ?_ <;> simp [prodCompLeftRightIso, Functor.LaxMonoidal.comp_ε]
  tensor x y := by
    refine Prod.hom_ext ?_ ?_ <;> simp [prodCompLeftRightIso, Functor.LaxMonoidal.comp_μ]

end Composites

section Sections

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  {T : C × D ⥤ M} [T.Monoidal]

/-- The products of the two sections generate as soon as the pairs do. -/
theorem isCocontDense_sections (hT : TensDual.IsCocontDense k T) :
    TensDual.IsCocontDense k
      ((Prod.sectL C (𝟙_ D) ⋙ T).prod (Prod.sectR (𝟙_ C) D ⋙ T) ⋙ tensor M) :=
  hT.of_iso (PrTensorLemmas.prodSectIso T).symm

/-- In a braided target the products of the two sections in the other order generate. -/
theorem isCocontDense_sections_swap [BraidedCategory M] (hT : TensDual.IsCocontDense k T) :
    TensDual.IsCocontDense k
      ((Prod.sectR (𝟙_ C) D ⋙ T).prod (Prod.sectL C (𝟙_ D) ⋙ T) ⋙ tensor M) :=
  (isCocontDense_comp_equivalence (CategoryTheory.Prod.swap D C)
    (isCocontDense_sections hT)).of_iso
    (NatIso.ofComponents (fun _ => β_ _ _) fun _ => BraidedCategory.braiding_naturality _ _)

end Sections

end BraidedDualizability.BrTensModel.Duals
