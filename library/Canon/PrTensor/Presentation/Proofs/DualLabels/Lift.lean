import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Zigzags

/-!
# Exact pairings over a monoidal functor

Let a monoidal functor be such that every endomorphism over an identity is invertible. A unit and
a counit above whose images the zigzags have inverses in the image of the functor then give an
exact pairing above.

* `BraidedDualizability.DualLabels.map_rightSnake`, `map_leftSnake`
* `BraidedDualizability.DualLabels.isIso_of_map_inverse`
* `BraidedDualizability.DualLabels.nonempty_exactPairing_of_lift`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.DualLabels

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {C : Type u₂} [Category.{v₂} C]
  [MonoidalCategory C] (F : D ⥤ C) [F.Monoidal] {x y : D}

/-- A monoidal functor carries the zigzag on the right object to that of the images. -/
theorem map_rightSnake (g : 𝟙_ D ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ D) :
    F.map (rightSnake g e) =
      rightSnake (ε F ≫ F.map g ≫ δ F x y) (μ F y x ≫ F.map e ≫ η F) := by
  simp only [rightSnake, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_leftUnitor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight]

/-- A monoidal functor carries the zigzag on the left object to that of the images. -/
theorem map_leftSnake (g : 𝟙_ D ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ D) :
    F.map (leftSnake g e) =
      leftSnake (ε F ≫ F.map g ≫ δ F x y) (μ F y x ≫ F.map e ≫ η F) := by
  simp only [leftSnake, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_rightUnitor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight]

variable (h : ∀ {z : D} (a : z ⟶ z), F.map a = 𝟙 (F.obj z) → IsIso a)

include h

omit [MonoidalCategory D] [MonoidalCategory C] [F.Monoidal] in
/-- A morphism over one with an inverse in the image is invertible. -/
theorem isIso_of_map_inverse (f : x ⟶ y) (f' : y ⟶ x) (h₁ : F.map f ≫ F.map f' = 𝟙 _)
    (h₂ : F.map f' ≫ F.map f = 𝟙 _) : IsIso f := by
  have := h (f ≫ f') (by rw [F.map_comp, h₁])
  have := h (f' ≫ f) (by rw [F.map_comp, h₂])
  have : IsSplitMono f := ⟨⟨⟨f' ≫ inv (f ≫ f'), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
  have : IsSplitEpi f := ⟨⟨⟨inv (f' ≫ f) ≫ f', by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  exact isIso_of_epi_of_isSplitMono f

/-- A unit and a counit whose images have zigzags with inverses in the image give an exact
pairing above. -/
theorem nonempty_exactPairing_of_lift (g : 𝟙_ D ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ D)
    (a : y ⟶ y) (b : x ⟶ x)
    (ha : rightSnake (ε F ≫ F.map g ≫ δ F x y) (μ F y x ≫ F.map e ≫ η F) ≫ F.map a = 𝟙 _ ∧
      F.map a ≫ rightSnake (ε F ≫ F.map g ≫ δ F x y) (μ F y x ≫ F.map e ≫ η F) = 𝟙 _)
    (hb : leftSnake (ε F ≫ F.map g ≫ δ F x y) (μ F y x ≫ F.map e ≫ η F) ≫ F.map b = 𝟙 _ ∧
      F.map b ≫ leftSnake (ε F ≫ F.map g ≫ δ F x y) (μ F y x ≫ F.map e ≫ η F) = 𝟙 _) :
    Nonempty (ExactPairing x y) := by
  rw [← map_rightSnake] at ha
  rw [← map_leftSnake] at hb
  exact nonempty_exactPairing_of_isIso_zigzags g e
    (isIso_of_map_inverse F h _ a ha.1 ha.2) (isIso_of_map_inverse F h _ b hb.1 hb.2)

end BraidedDualizability.DualLabels
