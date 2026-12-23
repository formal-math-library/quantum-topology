import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.CrossingTransport

/-!
# Crossings read after decoding

A crossing `κ` of objects decodes to a crossing `κ₀` along a monoidal functor if the image of `κ`,
read between the tensor constraints, becomes `κ₀` under a comparison of the object crossed over.
Crossings decode factor by factor in a product of functors, move along monoidal isomorphisms of
functors of pairs, and an equation of decoded crossings gives one of crossings when the functor
is faithful.

## Main definitions

* `BraidedDualizability.BrTensModel.DecodesTo`: a crossing decodes to another.

## Main results

* `BraidedDualizability.BrTensModel.DecodesTo.square`: a square of decoded crossings gives one of
  crossings.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] {F : P ⥤ C} [F.Monoidal]

/-- The crossing `κ` of `r` with `y` decodes to the crossing `κ₀` of `r₀` with `y₀`, along
comparisons `i` of `r` and `e` of `y`. -/
def DecodesTo (F : P ⥤ C) [F.Monoidal] {r y : P} {r₀ y₀ : C} (i : F.obj r ⟶ r₀)
    (e : F.obj y ⟶ y₀) (κ : r ⊗ y ⟶ y ⊗ r) (κ₀ : r₀ ⊗ y₀ ⟶ y₀ ⊗ r₀) : Prop :=
  (μ F r y ≫ F.map κ ≫ δ F y r) ≫ (e ⊗ₘ i) = (i ⊗ₘ e) ≫ κ₀

namespace DecodesTo

/-- The crossing of the unit decodes to that of the unit. -/
theorem unit (y : P) :
    DecodesTo F (η F) (𝟙 (F.obj y)) ((λ_ y).hom ≫ (ρ_ y).inv)
      ((λ_ (F.obj y)).hom ≫ (ρ_ (F.obj y)).inv) := by
  unfold DecodesTo
  rw [id_tensorHom, tensorHom_id, ← cancel_epi (ε F ▷ F.obj y)]
  conv_rhs => rw [← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight,
    Category.id_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (Canon.crossing_ε F y), ← MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.ε_η, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- A decoded crossing with a natural target moves along a morphism of the object crossed. -/
theorem of_natural {r y : P} {r₀ y₀ : C} {i : F.obj r ⟶ r₀} {κ : r ⊗ y ⟶ y ⊗ r}
    {β : r₀ ⊗ F.obj y ⟶ F.obj y ⊗ r₀} (h : DecodesTo F i (𝟙 _) κ β) (e : F.obj y ⟶ y₀)
    {β₀ : r₀ ⊗ y₀ ⟶ y₀ ⊗ r₀} (he : r₀ ◁ e ≫ β₀ = β ≫ e ▷ r₀) :
    DecodesTo F i e κ β₀ := by
  unfold DecodesTo at h ⊢
  rw [id_tensorHom, tensorHom_id] at h
  simp only [Category.assoc] at h ⊢
  rw [tensorHom_def' e i, reassoc_of% h, tensorHom_def i e, Category.assoc, he]

variable {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T] {R : Type u₄} [Category.{v₄} R]
  [MonoidalCategory R] {G : C ⥤ T} [G.Monoidal]

/-- A monoidal functor carries decoded crossings to crossings of images. -/
theorem map {r y : P} {r₀ y₀ : C} {i : F.obj r ⟶ r₀} {e : F.obj y ⟶ y₀} {κ : r ⊗ y ⟶ y ⊗ r}
    {κ₀ : r₀ ⊗ y₀ ⟶ y₀ ⊗ r₀} (h : DecodesTo F i e κ κ₀) (G : C ⥤ T) [G.Monoidal] :
    DecodesTo (F ⋙ G) (G.map i) (G.map e) κ (μ G r₀ y₀ ≫ G.map κ₀ ≫ δ G y₀ r₀) := by
  unfold DecodesTo at h ⊢
  rw [Canon.crossing_comp G F κ]
  simp only [Category.assoc]
  rw [δ_natural, ← G.map_comp_assoc, μ_natural_assoc, ← G.map_comp_assoc]
  exact congrArg (fun t ↦ μ G _ _ ≫ G.map t ≫ δ G _ _) h

/-- Decoding one factor after another decodes the crossing. -/
theorem of_iso {Φ : P ⥤ R} [Φ.Monoidal] {D : R ⥤ T} [D.Monoidal] {H : P ⥤ T} [H.Monoidal]
    (α : Φ ⋙ D ≅ H) [NatTrans.IsMonoidal α.hom] {r y : P} {r₀ y₀ : T} {i : H.obj r ⟶ r₀}
    {e : H.obj y ⟶ y₀} {κ : r ⊗ y ⟶ y ⊗ r} {κ₀ : r₀ ⊗ y₀ ⟶ y₀ ⊗ r₀}
    (h : DecodesTo H i e κ κ₀) :
    DecodesTo D (α.hom.app r ≫ i) (α.hom.app y ≫ e) (μ Φ r y ≫ Φ.map κ ≫ δ Φ y r) κ₀ := by
  unfold DecodesTo at h ⊢
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc] at h ⊢
  rw [← h, ← reassoc_of% (Canon.crossing_iso α κ)]
  simp

variable {P' : Type*} [Category P'] [MonoidalCategory P'] {C' : Type*} [Category C']
  [MonoidalCategory C'] {F' : P' ⥤ C'} [F'.Monoidal]

/-- Crossings decode factor by factor in a product. -/
theorem prod {r y : P} {r₀ y₀ : C} {i : F.obj r ⟶ r₀} {e : F.obj y ⟶ y₀} {κ : r ⊗ y ⟶ y ⊗ r}
    {κ₀ : r₀ ⊗ y₀ ⟶ y₀ ⊗ r₀} (h : DecodesTo F i e κ κ₀) {r' y' : P'} {r₀' y₀' : C'}
    {i' : F'.obj r' ⟶ r₀'} {e' : F'.obj y' ⟶ y₀'} {κ' : r' ⊗ y' ⟶ y' ⊗ r'}
    {κ₀' : r₀' ⊗ y₀' ⟶ y₀' ⊗ r₀'} (h' : DecodesTo F' i' e' κ' κ₀') :
    DecodesTo (F.prod F') (r := (r, r')) (y := (y, y')) (r₀ := (r₀, r₀')) (y₀ := (y₀, y₀'))
      (i ×ₘ i') (e ×ₘ e') (κ ×ₘ κ') (κ₀ ×ₘ κ₀') :=
  Prod.ext h h'

/-- A square of decoded crossings gives one of crossings, decoding being faithful. -/
theorem square {D : R ⥤ T} [D.Monoidal] [D.Faithful] {l r y : R} {κl : l ⊗ y ⟶ y ⊗ l}
    {κr : r ⊗ y ⟶ y ⊗ r} {m : l ⟶ r} {l₀ r₀ y₀ : T} {il : D.obj l ⟶ l₀} {ir : D.obj r ⟶ r₀}
    {e : D.obj y ⟶ y₀} {βl : l₀ ⊗ y₀ ⟶ y₀ ⊗ l₀} {βr : r₀ ⊗ y₀ ⟶ y₀ ⊗ r₀} {M : l₀ ⟶ r₀}
    (hl : DecodesTo D il e κl βl) (hr : DecodesTo D ir e κr βr) (he : IsIso e) (hir : IsIso ir)
    (hm : D.map m ≫ ir = il ≫ M) (h : βl ≫ y₀ ◁ M = M ▷ y₀ ≫ βr) :
    κl ≫ y ◁ m = m ▷ y ≫ κr := by
  apply D.map_injective
  have e₁ := Canon.crossing_transfer hir hm hl hr h
  rw [← cancel_epi (μ D l y), ← cancel_mono (δ D y r)]
  simp only [Functor.map_comp, Category.assoc, ← δ_natural_right, ← μ_natural_left_assoc]
  simpa only [Category.assoc] using e₁

end DecodesTo

end BraidedDualizability.BrTensModel

end
