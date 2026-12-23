import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition

/-!
# Crossings along a change of one factor

For a monoidal functor `F` and central objects `Z` of the target and `W` of the source, a morphism
`Z.1 ⟶ F W.1` crosses along `F` if it carries the half-braiding of `Z` at each `F y` to the image
of that of `W`. Such a morphism carries the crossing of a pair through a monoidal functor on
pairs to the crossing through the same functor with `F` put in one variable.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Duals.CrossesAlong`: the condition on the morphism.
* `BraidedDualizability.BrTensModel.Duals.pairCrossing_changeRight`, `pairCrossing_changeLeft`:
  the comparison of the crossings.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  {T : Type u₄} [Category.{v₄} T] [MonoidalCategory T]

/-- `s` carries the half-braiding of `Z` at the image of each `y` to the image of that of `W`. -/
def CrossesAlong (F : D ⥤ E) [F.Monoidal] (Z : Canon.DrinfeldCenter E)
    (W : Canon.DrinfeldCenter D) (s : Z.1 ⟶ F.obj W.1) : Prop :=
  ∀ y : D, (Z.2.β (F.obj y)).hom ≫ F.obj y ◁ s =
    s ▷ F.obj y ≫ μ F W.1 y ≫ F.map (W.2.β y).hom ≫ δ F y W.1

/-- The comparison of the units crosses along every monoidal functor. -/
theorem crossesAlong_ε (F : D ⥤ E) [F.Monoidal] :
    CrossesAlong F (𝟙_ (Canon.DrinfeldCenter E)) (𝟙_ (Canon.DrinfeldCenter D)) (ε F) := by
  intro y
  simp only [Canon.DrinfeldCenter.tensorUnit_β, Canon.DrinfeldCenter.tensorUnit_fst,
    Iso.trans_hom, Iso.symm_hom]
  simp [Functor.LaxMonoidal.left_unitality, Functor.OplaxMonoidal.right_unitality]

variable (F : D ⥤ E) [F.Monoidal]

/-- A morphism that crosses along `F` still does so between morphisms of the centres. -/
theorem CrossesAlong.comp {Z Z' : Canon.DrinfeldCenter E} {W W' : Canon.DrinfeldCenter D}
    {s : Z.1 ⟶ F.obj W.1} (h : CrossesAlong F Z W s) (f : Z' ⟶ Z) (g : W ⟶ W') :
    CrossesAlong F Z' W' (f.f ≫ s ≫ F.map g.f) := by
  intro y
  have hf := f.comm (F.obj y)
  have hg := g.comm y
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, μ_natural_left_assoc,
    ← F.map_comp_assoc, hg, F.map_comp_assoc, ← δ_natural_right, ← reassoc_of% h y,
    reassoc_of% hf, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]

/-- Two crossings past `F y` in turn. -/
theorem crossing_tensor (F : D ⥤ E) [F.Monoidal] {a a' : E} {w w' y : D} {s : a ⟶ F.obj w}
    {s' : a' ⟶ F.obj w'} {c : a ⊗ F.obj y ⟶ F.obj y ⊗ a} {c' : a' ⊗ F.obj y ⟶ F.obj y ⊗ a'}
    {d : w ⊗ y ⟶ y ⊗ w} {d' : w' ⊗ y ⟶ y ⊗ w'}
    (h : c ≫ F.obj y ◁ s = s ▷ F.obj y ≫ μ F w y ≫ F.map d ≫ δ F y w)
    (h' : c' ≫ F.obj y ◁ s' = s' ▷ F.obj y ≫ μ F w' y ≫ F.map d' ≫ δ F y w') :
    ((α_ a a' (F.obj y)).hom ≫ a ◁ c' ≫ (α_ a (F.obj y) a').inv ≫ c ▷ a' ≫
        (α_ (F.obj y) a a').hom) ≫ F.obj y ◁ ((s ⊗ₘ s') ≫ μ F w w') =
      ((s ⊗ₘ s') ≫ μ F w w') ▷ F.obj y ≫ μ F (w ⊗ w') y ≫
        F.map ((α_ w w' y).hom ≫ w ◁ d' ≫ (α_ w y w').inv ≫ d ▷ w' ≫ (α_ y w w').hom) ≫
          δ F y (w ⊗ w') := by
  have e : ((s ⊗ₘ s') ≫ μ F w w') ▷ F.obj y ≫ μ F (w ⊗ w') y ≫
        F.map ((α_ w w' y).hom ≫ w ◁ d' ≫ (α_ w y w').inv ≫ d ▷ w' ≫ (α_ y w w').hom) ≫
          δ F y (w ⊗ w') =
      (α_ _ _ _).hom ≫ a ◁ (s' ▷ F.obj y ≫ μ F w' y ≫ F.map d' ≫ δ F y w') ≫
        (α_ _ _ _).inv ≫ (s ▷ F.obj y ≫ μ F w y ≫ F.map d ≫ δ F y w) ▷ F.obj w' ≫
          (α_ _ _ _).hom ≫ F.obj y ◁ μ F w w' := by
    simp only [F.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp,
      Functor.Monoidal.whiskerRight_μ_δ_assoc]
    rw [tensorHom_def', comp_whiskerRight_assoc, associator_naturality_left_assoc,
      associator_naturality_middle_assoc]
    simp only [associator_inv_naturality_left_assoc, ← whisker_exchange_assoc]
  rw [e, ← h, ← h']
  simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_middle_assoc,
    associator_naturality_right_assoc]

/-- The tensor product of two morphisms that cross along `F` crosses along it. -/
theorem CrossesAlong.tensor {Z Z' : Canon.DrinfeldCenter E} {W W' : Canon.DrinfeldCenter D}
    {s : Z.1 ⟶ F.obj W.1} (hs : CrossesAlong F Z W s) {s' : Z'.1 ⟶ F.obj W'.1}
    (hs' : CrossesAlong F Z' W' s') :
    CrossesAlong F (Z ⊗ Z') (W ⊗ W') ((s ⊗ₘ s') ≫ μ F W.1 W'.1) := fun y =>
  crossing_tensor F (hs y) (hs' y)

/-- A braided functor carries the braidings by an object to those by its image. -/
theorem crossesAlong_ofBraided [BraidedCategory D] [BraidedCategory E] (F : D ⥤ E) [F.Braided]
    (x : D) :
    CrossesAlong F ((Center.ofBraided E).obj (F.obj x)) ((Center.ofBraided D).obj x)
      (𝟙 (F.obj x)) := by
  intro y
  change (β_ (F.obj x) (F.obj y)).hom ≫ F.obj y ◁ 𝟙 (F.obj x) =
    𝟙 (F.obj x) ▷ F.obj y ≫ μ F x y ≫ F.map (β_ x y).hom ≫ δ F y x
  simp [Functor.map_braiding]

/-- The crossing through a functor of pairs with `F` in the second variable. -/
theorem pairCrossing_changeRight (P : C × E ⥤ T) [P.Monoidal] (Z : Canon.DrinfeldCenter C)
    {W' : Canon.DrinfeldCenter E} {W : Canon.DrinfeldCenter D} {s : W'.1 ⟶ F.obj W.1}
    (hs : CrossesAlong F W' W s) (p : C × D) :
    Canon.pairCrossing P Z W' (p.1, F.obj p.2) ≫
        P.obj (p.1, F.obj p.2) ◁ P.map (Prod.mkHom (𝟙 Z.1) s) =
      P.map (Prod.mkHom (𝟙 Z.1) s) ▷ P.obj (p.1, F.obj p.2) ≫
        Canon.pairCrossing ((𝟭 C).prod F ⋙ P) Z W p := by
  simp only [Canon.pairCrossing, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ,
    Functor.comp_map, Functor.comp_obj, Category.assoc, ← P.map_comp_assoc, Functor.prod_obj,
    Functor.id_obj]
  rw [δ_natural_right, μ_natural_left_assoc, ← P.map_comp_assoc, ← P.map_comp_assoc]
  congr 3
  refine Prod.hom_ext ?_ ?_
  · simp
  · simpa using hs p.2

/-- The crossing through a functor of pairs with `F` in the first variable. -/
theorem pairCrossing_changeLeft (P : E × C ⥤ T) [P.Monoidal] (W : Canon.DrinfeldCenter C)
    {Z' : Canon.DrinfeldCenter E} {Z : Canon.DrinfeldCenter D} {s : Z'.1 ⟶ F.obj Z.1}
    (hs : CrossesAlong F Z' Z s) (p : D × C) :
    Canon.pairCrossing P Z' W (F.obj p.1, p.2) ≫
        P.obj (F.obj p.1, p.2) ◁ P.map (Prod.mkHom s (𝟙 W.1)) =
      P.map (Prod.mkHom s (𝟙 W.1)) ▷ P.obj (F.obj p.1, p.2) ≫
        Canon.pairCrossing (F.prod (𝟭 C) ⋙ P) Z W p := by
  simp only [Canon.pairCrossing, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ,
    Functor.comp_map, Functor.comp_obj, Category.assoc, ← P.map_comp_assoc, Functor.prod_obj,
    Functor.id_obj]
  rw [δ_natural_right, μ_natural_left_assoc, ← P.map_comp_assoc, ← P.map_comp_assoc]
  congr 3
  refine Prod.hom_ext ?_ ?_
  · simpa using hs p.1
  · simp

end BraidedDualizability.BrTensModel.Duals
