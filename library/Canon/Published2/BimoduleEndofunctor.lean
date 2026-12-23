import Canon.TensorCat.BimoduleFunctor
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The half-braiding of a bimodule endofunctor

A monoidal category `C` is a bimodule category over itself. A functor `F : C ⥤ C` that commutes
with both actions is determined by the object `F 𝟙`, and the two actions give this object a
half-braiding.

* `Published2.BimoduleEndofunctor.halfBraiding F`: the half-braiding on `F 𝟙`.
-/

namespace Published2.BimoduleEndofunctor

open CategoryTheory MonoidalCategory TensorCat Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

section

private theorem comp_eq_comp {C : Type u} [Category.{v} C] {X Y Z W : C} {r : X ⟶ Y} {x : Y ⟶ Z}
    {s : Z ⟶ W} {t : W ⟶ Z} {d : Y ⟶ X} {y : X ⟶ W} (h : x ≫ s = d ≫ y) (hr : r ≫ d = 𝟙 X)
    (hs : s ≫ t = 𝟙 Z) : r ≫ x = y ≫ t := by
  rw [← Category.comp_id x, ← hs, reassoc_of% h, reassoc_of% hr]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem halfBraiding_monoidal (F : C ⥤ C)
    (r : ∀ M V : C, F.obj M ⊗ V ⟶ F.obj (M ⊗ V)) (l : ∀ U M : C, F.obj (U ⊗ M) ⟶ U ⊗ F.obj M)
    (hr : ∀ {M M' : C} (f : M ⟶ M') (V : C), F.map f ▷ V ≫ r M' V = r M V ≫ F.map (f ▷ V))
    (hl : ∀ (U : C) {M M' : C} (f : M ⟶ M'), F.map (U ◁ f) ≫ l U M' = l U M ≫ U ◁ F.map f)
    (hra : ∀ M U V : C, r M (U ⊗ V) ≫ F.map (α_ M U V).inv =
      (α_ (F.obj M) U V).inv ≫ r M U ▷ V ≫ r (M ⊗ U) V)
    (hla : ∀ U V M : C, l (U ⊗ V) M ≫ (α_ U V (F.obj M)).hom =
      F.map (α_ U V M).hom ≫ l U (V ⊗ M) ≫ U ◁ l V M)
    (hm : ∀ U M V : C, r (U ⊗ M) V ≫ F.map (α_ U M V).hom ≫ l U (M ⊗ V) =
      l U M ▷ V ≫ (α_ U (F.obj M) V).hom ≫ U ◁ r M V) (U V : C) :
    r (𝟙_ C) (U ⊗ V) ≫ F.map ((λ_ (U ⊗ V)).hom ≫ (ρ_ (U ⊗ V)).inv) ≫ l (U ⊗ V) (𝟙_ C) =
      (α_ _ _ _).inv ≫ (r (𝟙_ C) U ≫ F.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫ l U (𝟙_ C)) ▷ V ≫
        (α_ _ _ _).hom ≫ U ◁ (r (𝟙_ C) V ≫ F.map ((λ_ V).hom ≫ (ρ_ V).inv) ≫ l V (𝟙_ C)) ≫
          (α_ _ _ _).inv := by
  have hc : (λ_ (U ⊗ V)).hom ≫ (ρ_ (U ⊗ V)).inv = (α_ (𝟙_ C) U V).inv ≫
      ((λ_ U).hom ≫ (ρ_ U).inv) ▷ V ≫ (α_ U (𝟙_ C) V).hom ≫ U ◁ ((λ_ V).hom ≫ (ρ_ V).inv) ≫
        (α_ U V (𝟙_ C)).inv := by
    monoidal
  have hla' : F.map (α_ U V (𝟙_ C)).inv ≫ l (U ⊗ V) (𝟙_ C) =
      l U (V ⊗ 𝟙_ C) ≫ U ◁ l V (𝟙_ C) ≫ (α_ U V (F.obj (𝟙_ C))).inv := by
    rw [← cancel_mono (α_ U V (F.obj (𝟙_ C))).hom, Category.assoc, hla, ← Functor.map_comp_assoc]
    simp
  rw [hc]
  generalize (λ_ U).hom ≫ (ρ_ U).inv = f
  generalize (λ_ V).hom ≫ (ρ_ V).inv = g
  simp only [Functor.map_comp, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% hra, ← reassoc_of% hr, hla', reassoc_of% hl, reassoc_of% hm]

private theorem halfBraiding_naturality (F : C ⥤ C)
    (r : ∀ V : C, F.obj (𝟙_ C) ⊗ V ⟶ F.obj (𝟙_ C ⊗ V))
    (l : ∀ V : C, F.obj (V ⊗ 𝟙_ C) ⟶ V ⊗ F.obj (𝟙_ C))
    (hr : ∀ {V V' : C} (f : V ⟶ V'), F.obj (𝟙_ C) ◁ f ≫ r V' = r V ≫ F.map (𝟙_ C ◁ f))
    (hl : ∀ {V V' : C} (f : V ⟶ V'), F.map (f ▷ 𝟙_ C) ≫ l V' = l V ≫ f ▷ F.obj (𝟙_ C))
    {U V : C} (f : U ⟶ V) :
    F.obj (𝟙_ C) ◁ f ≫ r V ≫ F.map ((λ_ V).hom ≫ (ρ_ V).inv) ≫ l V =
      (r U ≫ F.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫ l U) ≫ f ▷ F.obj (𝟙_ C) := by
  have h : 𝟙_ C ◁ f ≫ (λ_ V).hom ≫ (ρ_ V).inv = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ f ▷ 𝟙_ C := by
    simp
  rw [reassoc_of% hr, Category.assoc, Category.assoc, ← hl, ← Functor.map_comp_assoc, h,
    Functor.map_comp_assoc]

end

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

private theorem map_associator (F : BimoduleFunctor k C C C C) (U M V : C) :
    μᵣ F.toFunctor (U ⊗ M) V ≫ F.toFunctor.map (α_ U M V).hom ≫ δₗ F.toFunctor U (M ⊗ V) =
      δₗ F.toFunctor U M ▷ V ≫ (α_ U (F.toFunctor.obj M) V).hom ≫ U ◁ μᵣ F.toFunctor M V := by
  have h : F.toFunctor.map (α_ U M V).hom ≫ δₗ F.toFunctor U (M ⊗ V) ≫ U ◁ δᵣ F.toFunctor M V =
      δᵣ F.toFunctor (U ⊗ M) V ≫ δₗ F.toFunctor U M ▷ V ≫ (α_ U (F.toFunctor.obj M) V).hom :=
    F.middle U M V
  have h' : δᵣ F.toFunctor M V ≫ μᵣ F.toFunctor M V = 𝟙 (F.toFunctor.obj (M ⊗ V)) :=
    Functor.RightLinear.δᵣ_comp_μᵣ F.toFunctor M V
  refine (comp_eq_comp ((Category.assoc _ _ _).trans h)
    (Functor.RightLinear.μᵣ_comp_δᵣ F.toFunctor (U ⊗ M) V) ?_).trans (Category.assoc _ _ _)
  rw [← MonoidalCategory.whiskerLeft_comp, h', MonoidalCategory.whiskerLeft_id]
  rfl

/-- Let `F` be a bimodule endofunctor of the regular bimodule category `C`, that is, a right exact
linear functor `C ⥤ C` with compatible isomorphisms `F (U ⊗ M) ≅ U ⊗ F M` and `F (M ⊗ V) ≅ F M ⊗ V`.
The **half-braiding** of the object `F 𝟙` is the composite
`F 𝟙 ⊗ U ≅ F (𝟙 ⊗ U) ≅ F U ≅ F (U ⊗ 𝟙) ≅ U ⊗ F 𝟙`. It makes `F 𝟙` an object of the Drinfeld centre
of `C`. For a finite multitensor category `C` this is the equivalence between the bimodule
endofunctors of `C` and the centre.

Convention: a half-braiding of `X` consists of isomorphisms `X ⊗ U ≅ U ⊗ X`, as in Mathlib; those of the source go in the other direction and are their inverses. `C` may be any monoidal category that is linear over a field.

See more: egno-tensor-categories p.180 -/
def halfBraiding (F : BimoduleFunctor k C C C C) : HalfBraiding (F.toFunctor.obj (𝟙_ C)) where
  β U := Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ C) U ≪≫
    F.toFunctor.mapIso (λ_ U ≪≫ (ρ_ U).symm) ≪≫
      (Functor.LeftLinear.μₗIso F.toFunctor U (𝟙_ C)).symm
  monoidal := halfBraiding_monoidal F.toFunctor (μᵣ F.toFunctor) (δₗ F.toFunctor)
    (μᵣ_naturality_left F.toFunctor) (δₗ_naturality_right F.toFunctor)
    (μᵣ_associativity F.toFunctor) (δₗ_associativity F.toFunctor) (map_associator F)
  naturality := halfBraiding_naturality F.toFunctor (μᵣ F.toFunctor (𝟙_ C))
    (fun V => δₗ F.toFunctor V (𝟙_ C)) (μᵣ_naturality_right F.toFunctor (𝟙_ C))
    (fun f => δₗ_naturality_left F.toFunctor f (𝟙_ C))

end Published2.BimoduleEndofunctor
