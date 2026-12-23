import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Exchange of the middle factors along a morphism, under monoidal functors

For a morphism `g : z ⊗ c ⟶ c' ⊗ z'` the middle factors of `(x ⊗ z) ⊗ (c ⊗ w)` are exchanged
through `g`. Monoidal functors carry such exchanges to exchanges through the transported
morphism. A braiding, a half-braiding and the pairs of these on a product of categories are all
instances.

* `BraidedDualizability.BrTensModel.midSwap`: the exchange;
* `BraidedDualizability.BrTensModel.μ_map_midSwap`: its image under a monoidal functor.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open Functor.OplaxMonoidal (δ)

namespace BraidedDualizability.BrTensModel

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The middle factors exchanged through a morphism. -/
def midSwap (x : C) {z c c' z' : C} (g : z ⊗ c ⟶ c' ⊗ z') (w : C) :
    (x ⊗ z) ⊗ (c ⊗ w) ⟶ (x ⊗ c') ⊗ (z' ⊗ w) :=
  (α_ x z (c ⊗ w)).hom ≫
    x ◁ ((α_ z c w).inv ≫ g ▷ w ≫ (α_ c' z' w).hom) ≫ (α_ x c' (z' ⊗ w)).inv

/-- The exchange through a braiding is the usual one. -/
theorem midSwap_braiding [BraidedCategory C] (x z c w : C) :
    midSwap x (β_ z c).hom w = tensorμ x z c w := by
  simp [midSwap, tensorμ]

/-- In a product of monoidal categories the exchange is componentwise. -/
theorem midSwap_prod {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (x : C × D)
    {z c c' z' : C × D} (g : z ⊗ c ⟶ c' ⊗ z') (w : C × D) :
    midSwap x g w = Prod.mkHom (midSwap x.1 g.1 w.1) (midSwap x.2 g.2 w.2) :=
  rfl

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries an exchange to the exchange through the transported morphism. -/
@[reassoc]
theorem μ_map_midSwap (x : C) {z c c' z' : C} (g : z ⊗ c ⟶ c' ⊗ z') (w : C) :
    (μ F x z ⊗ₘ μ F c w) ≫ μ F (x ⊗ z) (c ⊗ w) ≫ F.map (midSwap x g w) =
      midSwap (F.obj x) (μ F z c ≫ F.map g ≫ δ F c' z') (F.obj w) ≫
        (μ F x c' ⊗ₘ μ F z' w) ≫ μ F (x ⊗ c') (z' ⊗ w) := by
  have h₁ : (μ F x z ⊗ₘ μ F c w) ≫ μ F (x ⊗ z) (c ⊗ w) ≫ F.map (α_ x z (c ⊗ w)).hom =
      (α_ _ _ _).hom ≫ F.obj x ◁ (F.obj z ◁ μ F c w ≫ μ F z (c ⊗ w)) ≫ μ F x (z ⊗ (c ⊗ w)) := by
    rw [tensorHom_def', Category.assoc, associativity, MonoidalCategory.whiskerLeft_comp,
      associator_naturality_right_assoc, Category.assoc]
  have h₂ : (F.obj x ◁ (F.obj c' ◁ μ F z' w ≫ μ F c' (z' ⊗ w))) ≫ μ F x (c' ⊗ (z' ⊗ w)) ≫
        F.map (α_ x c' (z' ⊗ w)).inv =
      (α_ _ _ _).inv ≫ (μ F x c' ⊗ₘ μ F z' w) ≫ μ F (x ⊗ c') (z' ⊗ w) := by
    rw [← cancel_epi (α_ (F.obj x) (F.obj c') (F.obj z' ⊗ F.obj w)).hom, Iso.hom_inv_id_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
      associativity_inv, Iso.hom_inv_id_assoc, tensorHom_def', Category.assoc]
  have h₃ : (F.obj z ◁ μ F c w ≫ μ F z (c ⊗ w)) ≫
        F.map ((α_ z c w).inv ≫ g ▷ w ≫ (α_ c' z' w).hom) =
      ((α_ _ _ _).inv ≫ (μ F z c ≫ F.map g ≫ δ F c' z') ▷ F.obj w ≫ (α_ _ _ _).hom) ≫
        (F.obj c' ◁ μ F z' w ≫ μ F c' (z' ⊗ w)) := by
    simp only [Functor.map_comp, Category.assoc]
    rw [associativity_inv_assoc, ← μ_natural_left_assoc, ← associativity,
      MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc (δ F c' z'), Functor.Monoidal.δ_μ]
    simp
  rw [midSwap, Functor.map_comp, Functor.map_comp, reassoc_of% h₁, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₃, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, h₂]
  simp [midSwap]

/-- A functor of two variables that is braided for the componentwise braiding commutes with the
exchanges of the middle factors. -/
theorem tensorμ_μ_prod {A B E : Type*} [Category A] [Category B] [Category E] [MonoidalCategory A]
    [MonoidalCategory B] [MonoidalCategory E] [BraidedCategory A] [BraidedCategory B]
    [BraidedCategory E] (T : A × B ⥤ E) [T.Monoidal] (hT : TensorCat.IsProdBraided T)
    (p q r s : A × B) :
    (μ T p q ⊗ₘ μ T r s) ≫ μ T (p ⊗ q) (r ⊗ s) ≫
        T.map (Prod.mkHom (tensorμ p.1 q.1 r.1 s.1) (tensorμ p.2 q.2 r.2 s.2)) =
      tensorμ (T.obj p) (T.obj q) (T.obj r) (T.obj s) ≫
        (μ T p r ⊗ₘ μ T q s) ≫ μ T (p ⊗ r) (q ⊗ s) := by
  have h := μ_map_midSwap T p (Prod.mkHom (β_ q.1 r.1).hom (β_ q.2 r.2).hom : q ⊗ r ⟶ r ⊗ q) s
  have hb : μ T q r ≫ T.map (Prod.mkHom (β_ q.1 r.1).hom (β_ q.2 r.2).hom : q ⊗ r ⟶ r ⊗ q) ≫
      δ T r q = (β_ (T.obj q) (T.obj r)).hom := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ δ T r q) (hT q.1 r.1 q.2 r.2)).trans (by simp)
  rw [hb, midSwap_braiding, midSwap_prod, midSwap_braiding, midSwap_braiding] at h
  exact h

end BraidedDualizability.BrTensModel
