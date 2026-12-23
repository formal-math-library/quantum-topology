/-
Adjunctions carried along equivalences at both ends.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions seen in frames

Let `e : a ≌ x` and `e' : a' ≌ y` be equivalences and let `F`, `G` between `a` and `a'` be
identified with `f`, `g` along them. An adjunction `f ⊣ g` gives one `F ⊣ G` whose unit and counit
are carried to those of the given one, and this is kept by whiskering with points.

* `BraidedDualizability.FramedAdjoint.exists_adjunction`: the adjunction.
* `BraidedDualizability.FramedAdjoint.unit_whisker`, `counit_whisker`: whiskered by points.
-/

namespace BraidedDualizability.FramedAdjoint

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a a' x y o : B} {F : a ⟶ a'} {G : a' ⟶ a}
  {e : a ⟶ x} {e' : a' ⟶ y} {f : x ⟶ y} {g : y ⟶ x}

/-- The left zigzag of cells carried to those of an adjunction. -/
theorem left_zigzag (ψF : F ≫ e' ≅ e ≫ f) (ψG : G ≫ e ≅ e' ≫ g) (adj : f ⊣ g)
    (hf : ∀ {s t : F ⟶ F}, s ▷ e' = t ▷ e' → s = t)
    {u : 𝟙 a ⟶ F ≫ G} {c : G ≫ F ⟶ 𝟙 a'}
    (hu : u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g = 𝟙 _ ⊗≫ e ◁ adj.unit ⊗≫ 𝟙 _)
    (hc : G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e' ◁ adj.counit = 𝟙 _ ⊗≫ c ▷ e' ⊗≫ 𝟙 _) :
    leftZigzag u c = (λ_ F).hom ≫ (ρ_ F).inv := by
  have key : (𝟙 _ ⊗≫ leftZigzag u c ⊗≫ 𝟙 _ : F ⟶ F) = 𝟙 F := hf (by
    calc _ = 𝟙 _ ⊗≫ u ▷ (F ≫ e') ⊗≫ F ◁ (𝟙 (G ≫ F ≫ e') ⊗≫ c ▷ e' ⊗≫ 𝟙 (e' ≫ 𝟙 y)) ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (u ▷ (F ≫ e') ≫ (F ≫ G) ◁ ψF.hom) ⊗≫ F ◁ ψG.hom ▷ f ⊗≫
            F ◁ e' ◁ adj.counit ⊗≫ 𝟙 _ := by
          rw [← hc]; bicategory
      _ = 𝟙 _ ⊗≫ ψF.hom ⊗≫ (u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ (ψF.hom ≫ ψF.inv) ▷ g) ▷ f ⊗≫
            F ◁ e' ◁ adj.counit ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ ψF.hom ⊗≫ (u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g) ▷ f ⊗≫
            (ψF.inv ▷ (g ≫ f) ≫ (F ≫ e') ◁ adj.counit) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ψF.hom ⊗≫ e ◁ leftZigzag adj.unit adj.counit ⊗≫ ψF.inv ⊗≫ 𝟙 _ := by
          rw [hu, ← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = (ψF.hom ≫ ψF.inv : F ≫ e' ⟶ F ≫ e') := by
          rw [adj.left_triangle]; bicategory
      _ = (𝟙 F) ▷ e' := by rw [Iso.hom_inv_id, id_whiskerRight])
  calc _ = (λ_ F).hom ≫ (𝟙 _ ⊗≫ leftZigzag u c ⊗≫ 𝟙 _ : F ⟶ F) ≫ (ρ_ F).inv := by bicategory
    _ = _ := by rw [key, Category.id_comp]

/-- The right zigzag of cells carried to those of an adjunction. -/
theorem right_zigzag (ψF : F ≫ e' ≅ e ≫ f) (ψG : G ≫ e ≅ e' ≫ g) (adj : f ⊣ g)
    (hf : ∀ {s t : G ⟶ G}, s ▷ e = t ▷ e → s = t)
    {u : 𝟙 a ⟶ F ≫ G} {c : G ≫ F ⟶ 𝟙 a'}
    (hu : u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g = 𝟙 _ ⊗≫ e ◁ adj.unit ⊗≫ 𝟙 _)
    (hc : G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e' ◁ adj.counit = 𝟙 _ ⊗≫ c ▷ e' ⊗≫ 𝟙 _) :
    rightZigzag u c = (ρ_ G).hom ≫ (λ_ G).inv := by
  have key : (𝟙 _ ⊗≫ rightZigzag u c ⊗≫ 𝟙 _ : G ⟶ G) = 𝟙 G := hf (by
    calc _ = 𝟙 _ ⊗≫ G ◁ (u ▷ e) ⊗≫ c ▷ (G ≫ e) ⊗≫ (ψG.hom ≫ ψG.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; simp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ G ◁ (u ▷ e) ⊗≫ (c ▷ (G ≫ e) ≫ 𝟙 a' ◁ ψG.hom) ⊗≫ ψG.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ G ◁ (u ▷ e ⊗≫ F ◁ ψG.hom) ⊗≫ (𝟙 (G ≫ F ≫ e') ⊗≫ c ▷ e' ⊗≫ 𝟙 (e' ≫ 𝟙 y)) ▷ g ⊗≫
            ψG.inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ G ◁ (u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g) ⊗≫ (ψG.hom ▷ f) ▷ g ⊗≫
            (e' ◁ adj.counit) ▷ g ⊗≫ ψG.inv ⊗≫ 𝟙 _ := by
          rw [← hc]; bicategory
      _ = 𝟙 _ ⊗≫ ((G ≫ e) ◁ adj.unit ≫ ψG.hom ▷ (f ≫ g)) ⊗≫
            (e' ◁ adj.counit) ▷ g ⊗≫ ψG.inv ⊗≫ 𝟙 _ := by
          rw [hu]; bicategory
      _ = 𝟙 _ ⊗≫ ψG.hom ⊗≫ e' ◁ rightZigzag adj.unit adj.counit ⊗≫ ψG.inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = (ψG.hom ≫ ψG.inv : G ≫ e ⟶ G ≫ e) := by
          rw [adj.right_triangle]; bicategory
      _ = (𝟙 G) ▷ e := by rw [Iso.hom_inv_id, id_whiskerRight])
  calc _ = (ρ_ G).hom ≫ (𝟙 _ ⊗≫ rightZigzag u c ⊗≫ 𝟙 _ : G ⟶ G) ≫ (λ_ G).inv := by bicategory
    _ = _ := by rw [key, Category.id_comp]

/-- An adjunction carried along equivalences at both ends. -/
theorem exists_adjunction (e₁ : a ≌ x) (e₂ : a' ≌ y) (ψF : F ≫ e₂.hom ≅ e₁.hom ≫ f)
    (ψG : G ≫ e₁.hom ≅ e₂.hom ≫ g) (adj : f ⊣ g) :
    ∃ adj' : F ⊣ G,
      adj'.unit ▷ e₁.hom ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g = 𝟙 _ ⊗≫ e₁.hom ◁ adj.unit ⊗≫ 𝟙 _ ∧
      G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e₂.hom ◁ adj.counit =
        𝟙 _ ⊗≫ adj'.counit ▷ e₂.hom ⊗≫ 𝟙 _ := by
  obtain ⟨u, hu⟩ := (e₁.postcompEquivalence a).functor.map_surjective
    (X := 𝟙 a) (Y := F ≫ G)
    (show 𝟙 a ≫ e₁.hom ⟶ (F ≫ G) ≫ e₁.hom from
      𝟙 _ ⊗≫ e₁.hom ◁ adj.unit ⊗≫ ψF.inv ▷ g ⊗≫ F ◁ ψG.inv ⊗≫ 𝟙 _)
  obtain ⟨c, hc⟩ := (e₂.postcompEquivalence a').functor.map_surjective
    (X := G ≫ F) (Y := 𝟙 a')
    (show (G ≫ F) ≫ e₂.hom ⟶ 𝟙 a' ≫ e₂.hom from
      𝟙 _ ⊗≫ G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e₂.hom ◁ adj.counit ⊗≫ 𝟙 _)
  change u ▷ e₁.hom = _ at hu
  change c ▷ e₂.hom = _ at hc
  have h₁ : u ▷ e₁.hom ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g = 𝟙 _ ⊗≫ e₁.hom ◁ adj.unit ⊗≫ 𝟙 _ := by
    rw [hu]
    calc _ = 𝟙 _ ⊗≫ e₁.hom ◁ adj.unit ⊗≫ ψF.inv ▷ g ⊗≫ F ◁ (ψG.inv ≫ ψG.hom) ⊗≫
          ψF.hom ▷ g := by bicategory
      _ = 𝟙 _ ⊗≫ e₁.hom ◁ adj.unit ⊗≫ (ψF.inv ≫ ψF.hom) ▷ g := by
          rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have h₂ : G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e₂.hom ◁ adj.counit = 𝟙 _ ⊗≫ c ▷ e₂.hom ⊗≫ 𝟙 _ := by
    rw [hc]; bicategory
  exact ⟨⟨u, c, left_zigzag ψF ψG adj (fun h => (e₂.postcompEquivalence a).functor.map_injective h)
      h₁ h₂,
    right_zigzag ψF ψG adj (fun h => (e₁.postcompEquivalence a').functor.map_injective h) h₁ h₂⟩,
    h₁, h₂⟩

/-- The carried unit whiskered by a 1-morphism identified with a point. -/
theorem unit_whisker {p : o ⟶ x} {P' : o ⟶ a} (β : P' ≫ e ≅ p) (ψF : F ≫ e' ≅ e ≫ f)
    (ψG : G ≫ e ≅ e' ≫ g) {η : 𝟙 x ⟶ f ≫ g} {u : 𝟙 a ⟶ F ≫ G}
    (hu : u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g = 𝟙 _ ⊗≫ e ◁ η ⊗≫ 𝟙 _) :
    (β.hom ≫ (ρ_ p).inv) ≫ p ◁ η =
      ((ρ_ P').inv ≫ P' ◁ u ≫ (α_ P' F G).inv) ▷ e ≫ (α_ (P' ≫ F) G e).hom ≫
        (P' ≫ F) ◁ ψG.hom ≫ (α_ _ e' g).inv ≫
        ((α_ P' F e').hom ≫ P' ◁ ψF.hom ≫ (α_ P' e f).inv ≫ β.hom ▷ f) ▷ g ≫ (α_ p f g).hom := by
  symm
  calc _ = 𝟙 _ ⊗≫ P' ◁ (u ▷ e ⊗≫ F ◁ ψG.hom ⊗≫ ψF.hom ▷ g) ⊗≫ β.hom ▷ (f ≫ g) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((P' ≫ e) ◁ η ≫ β.hom ▷ (f ≫ g)) ⊗≫ 𝟙 _ := by rw [hu]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The carried counit whiskered by a 1-morphism identified with a point. -/
theorem counit_whisker {q : o ⟶ y} {Q' : o ⟶ a'} (β : Q' ≫ e' ≅ q) (ψF : F ≫ e' ≅ e ≫ f)
    (ψG : G ≫ e ≅ e' ≫ g) {ε : g ≫ f ⟶ 𝟙 y} {c : G ≫ F ⟶ 𝟙 a'}
    (hc : G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e' ◁ ε = 𝟙 _ ⊗≫ c ▷ e' ⊗≫ 𝟙 _) :
    ((α_ (Q' ≫ G) F e').hom ≫ (Q' ≫ G) ◁ ψF.hom ≫ (α_ _ e f).inv ≫
        ((α_ Q' G e).hom ≫ Q' ◁ ψG.hom ≫ (α_ Q' e' g).inv ≫ β.hom ▷ g) ▷ f ≫ (α_ q g f).hom) ≫
      q ◁ ε =
      ((α_ Q' G F).hom ≫ Q' ◁ c ≫ (ρ_ Q').hom) ▷ e' ≫ β.hom ≫ (ρ_ q).inv := by
  calc _ = 𝟙 _ ⊗≫ Q' ◁ (G ◁ ψF.hom ⊗≫ ψG.hom ▷ f) ⊗≫ (β.hom ▷ (g ≫ f) ≫ q ◁ ε) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Q' ◁ (G ◁ ψF.hom ⊗≫ ψG.hom ▷ f ⊗≫ e' ◁ ε) ⊗≫ β.hom ▷ 𝟙 y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hc]; bicategory

end BraidedDualizability.FramedAdjoint
