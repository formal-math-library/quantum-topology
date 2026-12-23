/-
Pairs with invertible zigzags exchanging points and copoints along identifications.
-/
import Canon.PrTensor.Presentation.Proofs.DualLabels.Frames

/-!
# Pairs exchanging points and copoints

Let the zigzags of the labelled evaluation and coevaluation of an object and its reverse be
invertible. Along any identifications of the labelled objects with two objects and of the labelled
vector spaces with the unit, scalar multiples of the evaluation and coevaluation exchange the
point and the copoint exactly and still have invertible zigzags.

* `BraidedDualizability.DualLabels.isIso_snakes_scalar`: scalars keep zigzags invertible.
* `BraidedDualizability.DualLabels.Labels.exists_pair_exchanging`: the pair.
-/

noncomputable section

universe w' w u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.DualLabels

variable {k : Type u} [Field k] {R : SubBrTens k} {C : Type w} [Category.{w'} C]
  [MonoidalCategory C]

/-- Scalar multiples of a pair with invertible zigzags have invertible zigzags. -/
theorem isIso_snakes_scalar (s t : 𝟙_ C ≅ 𝟙_ C) {x y : C} {g : 𝟙_ C ⟶ x ⊗ y}
    {e : y ⊗ x ⟶ 𝟙_ C} (hr : IsIso (rightSnake g e)) (hl : IsIso (leftSnake g e)) :
    IsIso (rightSnake (s.hom ≫ g) (e ≫ t.hom)) ∧ IsIso (leftSnake (s.hom ≫ g) (e ≫ t.hom)) := by
  have h₁ : rightSnake (s.hom ≫ g) (e ≫ t.hom) =
      ((ρ_ y).symm ≪≫ whiskerLeftIso y s ≪≫ ρ_ y).hom ≫ rightSnake g e ≫
        ((λ_ y).symm ≪≫ whiskerRightIso t y ≪≫ λ_ y).hom := by simp [rightSnake]
  have h₂ : leftSnake (s.hom ≫ g) (e ≫ t.hom) =
      ((λ_ x).symm ≪≫ whiskerRightIso s x ≪≫ λ_ x).hom ≫ leftSnake g e ≫
        ((ρ_ x).symm ≪≫ whiskerLeftIso x t ≪≫ ρ_ x).hom := by simp [leftSnake]
  rw [h₁, h₂]
  exact ⟨inferInstance, inferInstance⟩

/-- A scalar whiskered before a morphism into the unit is that morphism followed by it. -/
theorem whiskerRight_leftUnitor_comp {y : C} (s : 𝟙_ C ⟶ 𝟙_ C) (g : y ⟶ 𝟙_ C) :
    s ▷ y ≫ (λ_ y).hom ≫ g = (λ_ y).hom ≫ g ≫ s := by
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_naturality_assoc]
  simp [unitors_equal]

/-- A point followed by a scalar whiskered beside it is the scalar followed by the point. -/
theorem comp_leftUnitor_inv_whiskerRight {y : C} (s : 𝟙_ C ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ y) :
    g ≫ (λ_ y).inv ≫ s ▷ y ≫ (λ_ y).hom = s ≫ g := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp [unitors_equal, unitors_inv_equal]

namespace Labels

variable (L : Labels R C) (hR : HasBopCells R) {X W W' : R.Obj}
  (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1) (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1)

/-- **Pairs exchanging points and copoints.** When the zigzags of the labelled pair are
invertible, so are those of a pair exchanging the point and the copoint along identifications. -/
theorem exists_pair_exchanging {gx gy : C} (i : L.obj X ≅ gx) (j : L.obj (bopObj hR X) ≅ gy)
    (ν : L.obj ⟨BrTensCat.vect k, R.obj_vect⟩ ≅ 𝟙_ C)
    (hr : IsIso (rightSnake (L.unit hR ρ) (L.counit hR π)))
    (hl : IsIso (leftSnake (L.unit hR ρ) (L.counit hR π))) :
    ∃ (coev : 𝟙_ C ⟶ gy ⊗ gx) (ev : gx ⊗ gy ⟶ 𝟙_ C),
      IsIso (rightSnake coev ev) ∧ IsIso (leftSnake coev ev) ∧
      (λ_ gy).inv ≫ (ν.inv ≫ L.point hR X ≫ i.hom) ▷ gy ≫ ev =
        j.inv ≫ L.copoint hR (bopObj hR X) ≫ ν.hom ∧
      coev ≫ (j.inv ≫ L.copoint hR (bopObj hR X) ≫ ν.hom) ▷ gx ≫ (λ_ gx).hom =
        ν.inv ≫ L.point hR X ≫ i.hom := by
  obtain ⟨z, -, h₂, -, h₄⟩ := L.zigzag_equations hR π ρ
  let s : 𝟙_ C ≅ 𝟙_ C := ν.symm ≪≫ L.vectIso.symm
  let c : 𝟙_ C ≅ 𝟙_ C := (s ≪≫ z).symm ≪≫ s.symm
  let d : 𝟙_ C ≅ 𝟙_ C := s ≪≫ s ≪≫ z
  have hν : ν.inv = s.hom ≫ L.vectIso.hom := by simp [s]
  have hν' : ν.hom = L.vectIso.inv ≫ s.inv := by simp [s]
  obtain ⟨hr', hl'⟩ := isIso_snakes_scalar d c hr hl
  refine ⟨(d.hom ≫ L.unit hR ρ) ≫ (j.hom ⊗ₘ i.hom),
    (i.inv ⊗ₘ j.inv) ≫ L.counit hR π ≫ c.hom, ?_, ?_, ?_, ?_⟩
  · rw [rightSnake_conj]
    infer_instance
  · rw [leftSnake_conj]
    infer_instance
  · rw [← cancel_epi j.hom, Iso.hom_inv_id_assoc, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc, tensorHom_def, Category.assoc, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [hν, hν', Category.assoc, comp_whiskerRight, Category.assoc, reassoc_of% h₂]
    rw [whiskerRight_leftUnitor_comp]
    simp [c]
  · rw [← cancel_mono i.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, tensorHom_def,
      ← leftUnitor_naturality, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    rw [hν, hν', ← Category.assoc (L.copoint hR (bopObj hR X)), comp_whiskerRight, Category.assoc,
      reassoc_of% h₄, ← Category.assoc L.vectIso.hom (L.point hR X),
      comp_leftUnitor_inv_whiskerRight]
    simp [d]

end Labels

end BraidedDualizability.DualLabels

end
