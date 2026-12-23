import Canon.Other.Proofs.Category.MiddleBalance
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.UnitInclusions

/-!
# Inclusions of factors and pairs of monoidal functors

Including a factor at the unit and applying a pair of monoidal functors is applying the functor on
that factor and including its value, monoidally.

## Main definitions

* `BraidedDualizability.BrTensModel.inclLeftFunctorIso`,
  `BraidedDualizability.BrTensModel.inclRightFunctorIso`: the two comparisons.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {P' : Type u₂} [Category.{v₂} P'] [MonoidalCategory P']
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D]
  (F : P ⥤ C) [F.Monoidal] (G : P' ⥤ D) [G.Monoidal]

/-- Applying a functor and including its value is including and applying a pair of functors. -/
def inclLeftFunctorIso : F ⋙ Canon.inclLeft C D ≅ Canon.inclLeft P P' ⋙ F.prod G :=
  NatIso.ofComponents (fun x ↦ (Iso.refl (F.obj x)).prod (Functor.Monoidal.εIso G)) fun {x y} f ↦ by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ ε G = ε G ≫ G.map (𝟙 _)
    simp

/-- The comparison of inclusions of the first factor is monoidal. -/
instance inclLeftFunctorIso_isMonoidal :
    NatTrans.IsMonoidal (inclLeftFunctorIso F G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, Canon.incl_ε.1]
    refine Prod.ext ?_ ?_
    · change (𝟙 (𝟙_ C) ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 (𝟙_ P))
      simp
    · change (𝟙 (𝟙_ D) ≫ 𝟙 _) ≫ ε G = ε G ≫ G.map (𝟙 (𝟙_ P'))
      simp
  tensor x y := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (Canon.incl_μ (F.obj x) (F.obj y) (𝟙_ D) (𝟙_ D)).1,
      (Canon.incl_μ x y (𝟙_ P') (𝟙_ P')).1]
    refine Prod.ext ?_ ?_
    · change (𝟙 (F.obj x ⊗ F.obj y) ≫ μ F x y) ≫ 𝟙 _ =
        (𝟙 (F.obj x) ⊗ₘ 𝟙 (F.obj y)) ≫ μ F x y ≫ F.map (𝟙 (x ⊗ y))
      simp
    · change ((λ_ (𝟙_ D)).hom ≫ 𝟙 _) ≫ ε G =
        (ε G ⊗ₘ ε G) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ P')).hom
      rw [Category.comp_id]
      exact (Canon.εε_μ_map_leftUnitor G).symm

/-- Applying a functor and including its value in the second factor is including and applying a
pair of functors. -/
def inclRightFunctorIso : G ⋙ Canon.inclRight C D ≅ Canon.inclRight P P' ⋙ F.prod G :=
  NatIso.ofComponents (fun y ↦ (Functor.Monoidal.εIso F).prod (Iso.refl (G.obj y))) fun {x y} f ↦ by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
    simp

/-- The comparison of inclusions of the second factor is monoidal. -/
instance inclRightFunctorIso_isMonoidal :
    NatTrans.IsMonoidal (inclRightFunctorIso F G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, Canon.incl_ε.2]
    refine Prod.ext ?_ ?_
    · change (𝟙 (𝟙_ C) ≫ 𝟙 _) ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ P))
      simp
    · change (𝟙 (𝟙_ D) ≫ ε G) ≫ 𝟙 _ = ε G ≫ G.map (𝟙 (𝟙_ P'))
      simp
  tensor x y := by
    simp only [Functor.LaxMonoidal.comp_μ,
      (Canon.incl_μ (𝟙_ C) (𝟙_ C) (G.obj x) (G.obj y)).2,
      (Canon.incl_μ (𝟙_ P) (𝟙_ P) x y).2]
    refine Prod.ext ?_ ?_
    · change ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ ε F =
        (ε F ⊗ₘ ε F) ≫ μ F _ _ ≫ F.map (λ_ (𝟙_ P)).hom
      rw [Category.comp_id]
      exact (Canon.εε_μ_map_leftUnitor F).symm
    · change (𝟙 (G.obj x ⊗ G.obj y) ≫ μ G x y) ≫ 𝟙 _ =
        (𝟙 (G.obj x) ⊗ₘ 𝟙 (G.obj y)) ≫ μ G x y ≫ G.map (𝟙 (x ⊗ y))
      simp

end BraidedDualizability.BrTensModel

end
