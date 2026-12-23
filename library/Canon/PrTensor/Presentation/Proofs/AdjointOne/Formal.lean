/-
Adjunctions in a bicategory from one universal 2-morphism, a section and an adjointable loop.
-/
import Canon.Lemmas.BraidedDualizability.AdjointAlongBase

/-!
# Adjunctions from one-sided universality and a loop

Let `f : a ⟶ b` and `g : b ⟶ a` be 1-morphisms of a bicategory with 2-morphisms
`η : 𝟙 a ⟶ f ≫ g` and `ε : g ≫ f ⟶ 𝟙 b`, which need not satisfy any identity.

* `nonempty_adjunction_of_unit`: if `j ↦ η ≫ f ◁ j` is surjective, and injective on endomorphisms
  of `g`, `f ◁ ε` has a section and the loop `f ≫ g` is a left adjoint, then `f` is left adjoint
  to `g`.
* `nonempty_adjunction_of_counit`: if `j ↦ g ◁ j ≫ ε` is surjective, and injective on endomorphisms
  of `f`, `g ◁ η` has a retraction and the loop `g ≫ f` is a right adjoint, then `f` is left
  adjoint to `g`.

Only the composites of `f` with `g` occur in the hypotheses, so the associator is never evaluated.
-/

namespace BraidedDualizability.AdjointOne

open CategoryTheory Bicategory Category
open BraidedDualizability.ThreeCells

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The unit followed by the zigzag on `g` is the unit followed by the zigzag on `f`. -/
theorem unit_comp_whiskerLeft_cozigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    η ≫ f ◁ cozigzag η ε = η ≫ zigzag η ε ▷ g := by
  calc η ≫ f ◁ cozigzag η ε
      = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by
        simp only [cozigzag]; bicategory
    _ = η ≫ zigzag η ε ▷ g := by
        rw [← whisker_exchange]; simp only [zigzag]; bicategory

/-- The zigzag on `g` followed by the counit is the zigzag on `f` followed by the counit. -/
theorem cozigzag_whiskerRight_comp_counit (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    cozigzag η ε ▷ f ≫ ε = g ◁ zigzag η ε ≫ ε := by
  calc cozigzag η ε ▷ f ≫ ε
      = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ (ε ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 _ := by
        simp only [cozigzag]; bicategory
    _ = g ◁ zigzag η ε ≫ ε := by
        rw [← whisker_exchange]; simp only [zigzag]; bicategory

/-- A unit universal among 2-morphisms into composites with `f`, a counit with a section after
whiskering, and a left adjoint loop `f ≫ g` give an adjunction. -/
theorem nonempty_adjunction_of_unit (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (hη : ∀ g' : b ⟶ a, Function.Surjective fun j : g ⟶ g' => η ≫ f ◁ j)
    (hη' : ∀ j : g ⟶ g, η ≫ f ◁ j = η → j = 𝟙 g)
    (hε : ∃ s : f ⟶ f ≫ g ≫ f, s ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f) [IsLeftAdjoint (f ≫ g)] :
    Nonempty (f ⊣ g) := by
  obtain ⟨s, hs⟩ := hε
  obtain ⟨k, hk⟩ := exists_factor_unit_right η hη (f ≫ g) (𝟙 _)
  let ε' : g ≫ f ⟶ 𝟙 b := g ◁ (s ≫ (α_ f g f).inv) ≫ (α_ g (f ≫ g) f).inv ≫ k ▷ f ≫ ε
  have hz : zigzag η ε' = 𝟙 f := by
    calc zigzag η ε'
        = 𝟙 _ ⊗≫ (η ▷ f ≫ (f ≫ g) ◁ (s ≫ (α_ f g f).inv)) ⊗≫ f ◁ (k ▷ f ≫ ε) ⊗≫ 𝟙 f := by
          simp only [zigzag, ε']; bicategory
      _ = s ⊗≫ ((λ_ (f ≫ g)).inv ≫ η ▷ (f ≫ g) ≫ (α_ f g (f ≫ g)).hom ≫ f ◁ k) ▷ f ⊗≫
            f ◁ ε ⊗≫ 𝟙 f := by
          rw [← whisker_exchange]; bicategory
      _ = s ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by rw [← hk]; bicategory
      _ = 𝟙 f := by
          refine Eq.trans ?_ hs
          bicategory
  have hw : cozigzag η ε' = 𝟙 g :=
    hη' _ (by rw [unit_comp_whiskerLeft_cozigzag, hz, id_whiskerRight, comp_id])
  have : IsIso (zigzag η ε') := by rw [hz]; infer_instance
  have : IsIso (cozigzag η ε') := by rw [hw]; infer_instance
  exact nonempty_adjunction_of_isIso_zigzags η ε'

/-- A counit universal among 2-morphisms out of composites with `g`, a unit with a retraction
after whiskering, and a right adjoint loop `g ≫ f` give an adjunction. -/
theorem nonempty_adjunction_of_counit (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (hε : ∀ f' : a ⟶ b, Function.Surjective fun j : f' ⟶ f => g ◁ j ≫ ε)
    (hε' : ∀ j : f ⟶ f, g ◁ j ≫ ε = ε → j = 𝟙 f)
    (hη : ∃ r : g ≫ f ≫ g ⟶ g, (ρ_ g).inv ≫ g ◁ η ≫ r = 𝟙 g) [IsRightAdjoint (g ≫ f)] :
    Nonempty (f ⊣ g) := by
  obtain ⟨r, hr⟩ := hη
  let adj := Adjunction.ofIsRightAdjoint (g ≫ f)
  obtain ⟨j, hj⟩ := hε (f ≫ leftAdjoint (g ≫ f))
    ((α_ g f (leftAdjoint (g ≫ f))).inv ≫ adj.counit)
  have hj' : g ◁ j ≫ ε = (α_ g f (leftAdjoint (g ≫ f))).inv ≫ adj.counit := hj
  let k : f ⟶ f ≫ g ≫ f :=
    (ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ f (leftAdjoint (g ≫ f)) (g ≫ f)).inv ≫ j ▷ (g ≫ f)
  have hk : g ◁ k ≫ (α_ g f (g ≫ f)).inv ≫ ε ▷ (g ≫ f) ≫ (λ_ (g ≫ f)).hom = 𝟙 (g ≫ f) := by
    calc g ◁ k ≫ (α_ g f (g ≫ f)).inv ≫ ε ▷ (g ≫ f) ≫ (λ_ (g ≫ f)).hom
        = 𝟙 _ ⊗≫ g ◁ f ◁ adj.unit ⊗≫ (g ◁ j ≫ ε) ▷ (g ≫ f) ⊗≫ 𝟙 _ := by
          simp only [k]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          rw [hj']; simp only [rightZigzag]; bicategory
      _ = 𝟙 _ := by rw [adj.right_triangle]; bicategory
  let η' : 𝟙 a ⟶ f ≫ g :=
    η ≫ k ▷ g ≫ (α_ f (g ≫ f) g).hom ≫ f ◁ ((α_ g f g).hom ≫ r)
  have hw : cozigzag η' ε = 𝟙 g := by
    calc cozigzag η' ε
        = 𝟙 _ ⊗≫ g ◁ η ⊗≫ g ◁ k ▷ g ⊗≫ ((g ≫ f) ◁ r ≫ ε ▷ g) ⊗≫ 𝟙 g := by
          simp only [cozigzag, η']; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ η ⊗≫
            (g ◁ k ≫ (α_ g f (g ≫ f)).inv ≫ ε ▷ (g ≫ f) ≫ (λ_ (g ≫ f)).hom) ▷ g ⊗≫ r := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ η ⊗≫ r := by rw [hk]; bicategory
      _ = 𝟙 g := by
          refine Eq.trans ?_ hr
          bicategory
  have hz : zigzag η' ε = 𝟙 f :=
    hε' _ (by rw [← cozigzag_whiskerRight_comp_counit, hw, id_whiskerRight, id_comp])
  have : IsIso (zigzag η' ε) := by rw [hz]; infer_instance
  have : IsIso (cozigzag η' ε) := by rw [hw]; infer_instance
  exact nonempty_adjunction_of_isIso_zigzags η' ε

end BraidedDualizability.AdjointOne
