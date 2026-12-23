import Canon.Other.Proofs.Lemmas.Category.BraidingEvaluation
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Zigzag

/-!
# The network of a positive block

The slices of the block of a positive 4-simplex, closed by five morphisms bent down to
functionals, contract to the trace of the network of the simplex.

## Main result

* `Canon.CraneYetter.positive_network`
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.CraneYetter

open StateSum

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

omit [RibbonCategory C] in
private theorem braiding_slide (X Z : C) :
    (β_ (Xᘁ : C) Z).hom ▷ X ⊗≫ Z ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 Z =
      𝟙 (((Xᘁ : C) ⊗ Z) ⊗ X) ⊗≫ (Xᘁ : C) ◁ (β_ X Z).inv ⊗≫ ε_ X (Xᘁ : C) ▷ Z ⊗≫ 𝟙 Z := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ (Xᘁ : C) Z).hom ▷ X ⊗≫ Z ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 Z := by monoidal
    _ = _ := by rw [braiding_evaluation_slide]; monoidal

omit [RibbonCategory C] in
private theorem crossing_contraction (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014) :
    𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
        a134 ◁ ((β_ ((a134ᘁ : C) ⊗ a034) a123).hom ▷ a013 ⊗≫
          a123 ◁ bendL (Iso.refl (a134ᘁ : C)) g2) =
      𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g2 ⊗≫
        (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014) := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [bendL, capL, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          a134 ◁ ((a134ᘁ : C) ◁ (β_ a034 a123).hom ▷ a013 ⊗≫
            ((β_ (a134ᘁ : C) a123).hom ▷ (a034 ⊗ a013) ≫ (a123 ⊗ (a134ᘁ : C)) ◁ g2) ⊗≫
            a123 ◁ ε_ a134 (a134ᘁ : C) ▷ a014 ⊗≫ 𝟙 _) := by monoidal
    _ = 𝟙 _ ⊗≫ η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          a134 ◁ ((a134ᘁ : C) ◁ (β_ a034 a123).hom ▷ a013 ⊗≫ ((a134ᘁ : C) ⊗ a123) ◁ g2 ⊗≫
            ((β_ (a134ᘁ : C) a123).hom ▷ a134 ⊗≫ a123 ◁ ε_ a134 (a134ᘁ : C) ⊗≫ 𝟙 a123) ▷
              a014) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ≫ (a134 ⊗ (a134ᘁ : C)) ◁
          (𝟙 _ ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g2 ⊗≫ (β_ a134 a123).inv ▷ a014 ⊗≫
            𝟙 (a134 ⊗ a123 ⊗ a014))) ⊗≫ a134 ◁ ε_ a134 (a134ᘁ : C) ▷ (a123 ⊗ a014) ⊗≫ 𝟙 _ := by
      rw [braiding_slide]; monoidal
    _ = (𝟙 _ ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g2 ⊗≫ (β_ a134 a123).inv ▷ a014 ⊗≫
            𝟙 (a134 ⊗ a123 ⊗ a014)) ⊗≫
          (η_ a134 (a134ᘁ : C) ▷ a134 ⊗≫ a134 ◁ ε_ a134 (a134ᘁ : C)) ▷ (a123 ⊗ a014) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

private theorem positive_contraction (g4 : a023 ⊗ a012 ⟶ a123 ⊗ a013)
    (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014) (g0 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
    (f3 : a124 ⊗ a014 ⟶ a024 ⊗ a012) (f1 : a234 ⊗ a024 ⟶ a034 ⊗ a023) :
    𝟙 (𝟙_ C) ⊗≫ pivotalCoevaluation a013 ⊗≫
      (a013ᘁ : C) ◁ pivotalCoevaluation a123 ▷ a013 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) : C) ◁
        (η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ (a234ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷
            (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ η_ a024 (a024ᘁ : C) ▷
            ((a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ η_ a012 (a012ᘁ : C) ▷
            ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C)) ◁
            η_ a124 (a124ᘁ : C) ▷
            ((a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124 ⊗ (a124ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a134) ◁ (β_ ((a134ᘁ : C) ⊗ a034 : C) a123).hom ▷ a013 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124 ⊗ (a124ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a134 ⊗ a123) ◁ η_ a014 (a014ᘁ : C) ▷ ((a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124 ⊗ (a124ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a134 ⊗ a123 ⊗ a014) ◁
            ((a014ᘁ : C) ◁ bendL (Iso.refl (a134ᘁ : C)) g2 ≫ ε_ a014 (a014ᘁ : C)) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124) ◁
            ((a124ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
          𝟙 (a023 ⊗ a012)) ⊗≫
      ((a013ᘁ : C) ◁ bendL (Iso.refl (a123ᘁ : C)) g4 ≫ ε_ a013 (a013ᘁ : C)) =
    catTrace (a034 ◁ g4 ≫ (α_ a034 a123 a013).inv ≫ (β_ a034 a123).hom ▷ a013 ≫
      (α_ a123 a034 a013).hom ≫ a123 ◁ g2 ≫ (α_ a123 a134 a014).inv ≫
      (β_ a134 a123).inv ▷ a014 ≫ g0 ▷ a014 ≫ (α_ a234 a124 a014).hom ≫
      a234 ◁ f3 ≫ (α_ a234 a024 a012).inv ≫ f1 ▷ a012 ≫ (α_ a034 a023 a012).hom) := by
  set R : a034 ⊗ a123 ⊗ a013 ⟶ a034 ⊗ a023 ⊗ a012 := (α_ a034 a123 a013).inv ≫
      (β_ a034 a123).hom ▷ a013 ≫
      (α_ a123 a034 a013).hom ≫ a123 ◁ g2 ≫ (α_ a123 a134 a014).inv ≫
      (β_ a134 a123).inv ▷ a014 ≫ g0 ▷ a014 ≫ (α_ a234 a124 a014).hom ≫
      a234 ◁ f3 ≫ (α_ a234 a024 a012).inv ≫ f1 ▷ a012 ≫ (α_ a034 a023 a012).hom with hR
  have inner : η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ (a234ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷
            (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ η_ a024 (a024ᘁ : C) ▷
            ((a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ η_ a012 (a012ᘁ : C) ▷
            ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C)) ◁
            η_ a124 (a124ᘁ : C) ▷
            ((a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124 ⊗ (a124ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a134) ◁ (β_ ((a134ᘁ : C) ⊗ a034 : C) a123).hom ▷ a013 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124 ⊗ (a124ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a134 ⊗ a123) ◁ η_ a014 (a014ᘁ : C) ▷ ((a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124 ⊗ (a124ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a134 ⊗ a123 ⊗ a014) ◁
            ((a014ᘁ : C) ◁ bendL (Iso.refl (a134ᘁ : C)) g2 ≫ ε_ a014 (a014ᘁ : C)) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
            a124) ◁
            ((a124ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
          𝟙 (a023 ⊗ a012) = 𝟙 _ ⊗≫ leftPartialTrace a034 R := by
    let E₂ : 𝟙_ C ⟶ (a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) :=
      𝟙 _ ⊗≫ η_ a024 (a024ᘁ : C) ⊗≫ a024 ◁ η_ a012 (a012ᘁ : C) ▷ (a024ᘁ : C) ⊗≫ 𝟙 _
    let E : 𝟙_ C ⟶ (a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ (a124ᘁ : C) :=
      E₂ ⊗≫ ((a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C)) ◁ η_ a124 (a124ᘁ : C) ⊗≫ 𝟙 _
    let Q : (((a134ᘁ : C) ⊗ a034) ⊗ a123) ⊗ a013 ⟶ a123 ⊗ a014 :=
      (β_ ((a134ᘁ : C) ⊗ a034) a123).hom ▷ a013 ⊗≫ a123 ◁ bendL (Iso.refl (a134ᘁ : C)) g2
    calc
      _ = 𝟙 _ ⊗≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ (a234ᘁ : C)) ◁
            η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ (E ▷ ((((a234ᘁ : C) ⊗ a134)) ⊗
            ((((a134ᘁ : C) ⊗ a034) ⊗ a123) ⊗ a013)) ≫
            ((a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ (a124ᘁ : C)) ◁
              ((((a234ᘁ : C) ⊗ a134)) ◁ ((β_ ((a134ᘁ : C) ⊗ a034) a123).hom ▷ a013 ⊗≫ a123 ◁
                ((λ_ ((a134ᘁ : C) ⊗ a034 ⊗ a013)).inv ≫ η_ a014 (a014ᘁ : C) ▷ ((a134ᘁ : C) ⊗
                  a034 ⊗ a013) ≫ (α_ _ _ _).hom ≫ a014 ◁
                  ((a014ᘁ : C) ◁ bendL (Iso.refl (a134ᘁ : C)) g2 ≫ ε_ a014 (a014ᘁ : C)) ≫
                  (ρ_ a014).hom)))) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
              a124) ◁
            ((a124ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        simp only [E, E₂]
        monoidal
      _ = 𝟙 _ ⊗≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ (a234ᘁ : C)) ◁
            (𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
              a134 ◁ Q) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ E ▷ ((a234ᘁ : C) ⊗ a134 ⊗ a123 ⊗ a014) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
              a124) ◁
            ((a124ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        rw [cup_comp_functional, ← whisker_exchange]
        simp only [Q]
        monoidal
      _ = 𝟙 _ ⊗≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ (η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ≫
            (a234 ⊗ (a234ᘁ : C)) ◁ (𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫
              a123 ◁ g2 ⊗≫
              (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014))) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ E ▷ ((a234ᘁ : C) ⊗ a134 ⊗ a123 ⊗ a014) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
              a124) ◁
            ((a124ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        simp only [Q]
        rw [crossing_contraction]
        monoidal
      _ = 𝟙 _ ⊗≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ (𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷
            a013 ⊗≫ a123 ◁ g2 ⊗≫
              (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014)) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a134 ⊗ a123 ⊗ a014) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ (E₂ ▷ (((a234ᘁ : C) ⊗ a134 ⊗ a123) ⊗ a014) ≫
            ((a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C)) ◁
              (((λ_ ((a234ᘁ : C) ⊗ a134 ⊗ a123)).inv ≫ η_ a124 (a124ᘁ : C) ▷ ((a234ᘁ : C) ⊗
                a134 ⊗ a123) ≫ (α_ _ _ _).hom ≫ a124 ◁
                ((a124ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ≫
                (ρ_ a124).hom) ▷ a014)) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        rw [← whisker_exchange]
        simp only [E]
        monoidal
      _ = 𝟙 _ ⊗≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ (𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷
            a013 ⊗≫ a123 ◁ g2 ⊗≫
              (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014)) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ ((λ_ (a134 ⊗ a123)).inv ≫
            η_ a234 (a234ᘁ : C) ▷ (a134 ⊗ a123) ≫ (α_ _ _ _).hom ≫
            a234 ◁ bendL (Iso.refl (a234ᘁ : C)) g0) ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ E₂ ▷ (a124 ⊗ a014) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        rw [cup_comp_functional, ← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ (𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷
            a013 ⊗≫ a123 ◁ g2 ⊗≫
              (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014)) ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ g0 ▷ a014 ⊗≫
          (a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ ((λ_ (a124 ⊗ a014)).inv ≫
            η_ a024 (a024ᘁ : C) ▷ (a124 ⊗ a014) ≫
            (α_ _ _ _).hom ≫ a024 ◁
            ((λ_ ((a024ᘁ : C) ⊗ a124 ⊗ a014)).inv ≫ η_ a012 (a012ᘁ : C) ▷ ((a024ᘁ : C) ⊗ a124 ⊗
              a014) ≫ (α_ _ _ _).hom ≫ a012 ◁
              ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ≫
              (ρ_ a012).hom)) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        rw [cup_comp_bendL]
        simp only [E₂]
        monoidal
      _ = 𝟙 _ ⊗≫ (η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ≫ (a023 ⊗ (a023ᘁ : C)) ◁
            (𝟙 (a123 ⊗ a013) ⊗≫ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫ (a034ᘁ : C) ◁
              ((𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g2 ⊗≫
              (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014)) ⊗≫ g0 ▷ a014 ⊗≫ a234 ◁ f3) ⊗≫
              𝟙 ((((a034ᘁ : C) ⊗ a234 ⊗ a024)) ⊗ a012))) ⊗≫
          a023 ◁ ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ▷ a012 ⊗≫
            𝟙 (a023 ⊗ a012) := by
        rw [cup_comp_functional, cup_comp_bendL]
        monoidal
      _ = 𝟙 _ ⊗≫ pivotalCoevaluation a034 ▷ (a123 ⊗ a013) ⊗≫ (a034ᘁ : C) ◁
            ((𝟙 (a034 ⊗ a123 ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g2 ⊗≫
              (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 (a134 ⊗ a123 ⊗ a014)) ⊗≫ g0 ▷ a014 ⊗≫ a234 ◁ f3) ⊗≫
          ((λ_ ((a034ᘁ : C) ⊗ a234 ⊗ a024)).inv ≫
            η_ a023 (a023ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a234 ⊗ a024) ≫ (α_ _ _ _).hom ≫ a023 ◁
              ((a023ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ≫
              (ρ_ a023).hom) ▷ a012 ⊗≫ 𝟙 (a023 ⊗ a012) := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [cup_comp_functional, leftPartialTrace_eq, hR]
        simp only [bendL, capL, Iso.refl_hom, id_whiskerRight, Category.id_comp]
        monoidal
  rw [inner]
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ pivotalCoevaluation a013 ⊗≫ (a013ᘁ : C) ◁
          (𝟙 a013 ⊗≫ pivotalCoevaluation a123 ▷ a013 ⊗≫
            (a123ᘁ : C) ◁ (leftPartialTrace a034 R ≫ g4) ⊗≫ ε_ a123 (a123ᘁ : C) ▷ a013 ⊗≫
              𝟙 a013) ⊗≫
          ε_ a013 (a013ᘁ : C) := by
      simp only [bendL, capL, Iso.refl_hom, id_whiskerRight, Category.id_comp]
      monoidal
    _ = rightCatTrace (leftPartialTrace a123 (leftPartialTrace a034 R ≫ g4)) := by
      generalize leftPartialTrace a034 R = L
      rw [rightCatTrace_eq_leftPartialTrace, leftPartialTrace_eq, leftPartialTrace_eq]
      monoidal
    _ = rightCatTrace (R ≫ a034 ◁ g4) := by
      rw [← rightCatTrace_tensor_eq, rightCatTrace_tensor_eq (R ≫ a034 ◁ g4),
        ← Category.id_comp (leftPartialTrace a034 R ≫ g4), ← leftPartialTrace_naturality]
      simp
    _ = _ := by rw [← IsSpherical.trace_eq, catTrace_comp_comm]

omit [RibbonCategory C] in
private theorem positive_passes (ψ4 : ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗
  a012) ⟶ 𝟙_ C) (ψ1 : ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ⟶ 𝟙_ C) (ψ3 : ((a012ᘁ : C) ⊗
    (a024ᘁ : C) ⊗ a124 ⊗ a014) ⟶ 𝟙_ C)
    (ψ0 : ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ⟶ 𝟙_ C) (ψ2 : ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗
      a034 ⊗ a013) ⟶ 𝟙_ C) :
    𝟙 (((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
      (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ⊗ ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ⊗ a014 ⊗
        ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ◁ (β_ a014 ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗
          a123)).inv ▷ ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023) ◁ (β_ a012 ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗
        a024)).inv ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗
          a134 ⊗ a123 ⊗ (a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ◁ ψ2 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014) ◁ ψ0 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ ψ3 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012) ◁ ψ1 ⊗≫
      ψ4 =
    𝟙 (((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
      (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ⊗ ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ⊗ a014 ⊗
        ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123 ⊗ a014) ◁ ψ2 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ◁ ψ0 ▷ a014 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁ ψ3 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023) ◁ ψ1 ▷ a012 ⊗≫
      ψ4 := by
  calc
    _ = 𝟙 _ ⊗≫ ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
      a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ◁ (β_ a014 ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗
        a123)).inv ▷ ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023) ◁ ((β_ a012 ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗
        a024)).inv ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗
          a134 ⊗ a123 ⊗ (a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ≫
        (a012 ⊗ ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024)) ◁ (𝟙 _ ⊗≫ ((a012ᘁ : C) ⊗
          (a024ᘁ : C) ⊗ a124 ⊗ a014 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ◁ ψ2 ⊗≫
          ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014) ◁ ψ0 ⊗≫ ψ3)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012) ◁ ψ1 ⊗≫ ψ4 := by monoidal
    _ = 𝟙 _ ⊗≫ ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
      a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ◁ ((β_ a014 ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗
        a123)).inv ▷ ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ≫ (a014 ⊗ ((a124ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a134 ⊗ a123)) ◁ ψ2) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014) ◁ ψ0 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁ ψ3 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023) ◁ ((β_ a012 ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗
        a024)).inv ≫ a012 ◁ ψ1 ≫ (ρ_ a012).hom) ⊗≫ ψ4 := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
      a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123 ⊗
        a014) ◁ ψ2 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ◁ ((β_ a014 ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗
          a123)).inv ≫ a014 ◁ ψ0 ≫ (ρ_ a014).hom) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁ ψ3 ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023) ◁ ((β_ a012 ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗
        a024)).inv ≫ a012 ◁ ψ1 ≫ (ρ_ a012).hom) ⊗≫ ψ4 := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [braiding_inv_comp_functional, braiding_inv_comp_functional]; monoidal

/-- The network of a positive block, closed by the maps of its tetrahedra, is the network of a
positive 4-simplex. -/
theorem positive_network (g4 : a023 ⊗ a012 ⟶ a123 ⊗ a013)
    (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014) (g0 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
    (f3 : a124 ⊗ a014 ⟶ a024 ⊗ a012) (f1 : a234 ⊗ a024 ⟶ a034 ⊗ a023) :
    𝟙 (𝟙_ C) ⊗≫
        pivotalCoevaluation a013 ⊗≫
        (a013ᘁ : C) ◁ pivotalCoevaluation a123 ▷ a013 ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C)) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a123 ⊗
          a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷
          (a034 ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ (a234ᘁ : C)) ◁
          η_ a134 (a134ᘁ : C) ▷ (a034 ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁
          η_ a024 (a024ᘁ : C) ▷ ((a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁
          η_ a012 (a012ᘁ : C) ▷ ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗
            a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
          (a012ᘁ : C) ⊗ (a024ᘁ : C)) ◁ η_ a124 (a124ᘁ : C) ▷ ((a234ᘁ : C) ⊗ a134 ⊗
            (a134ᘁ : C) ⊗ a034 ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
          (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134) ◁
            (β_ ((a134ᘁ : C) ⊗ a034) a123).hom ▷ a013 ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
          (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ◁
            η_ a014 (a014ᘁ : C) ▷ ((a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
      (𝟙 (((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ⊗ ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ⊗ a014 ⊗
          ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124) ◁ (β_ a014 ((a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗
          a123)).inv ▷ ((a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023) ◁ (β_ a012 ((a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗
        a024)).inv ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗
          a134 ⊗ a123 ⊗ (a014ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a034 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014 ⊗ (a124ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a134 ⊗ a123) ◁
          ((a014ᘁ : C) ◁ bendL (Iso.refl (a134ᘁ : C)) g2 ≫ ε_ a014 (a014ᘁ : C)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗
        (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ a124 ⊗ a014) ◁ ((a124ᘁ : C) ◁
          bendL (Iso.refl (a234ᘁ : C)) g0 ≫ ε_ a124 (a124ᘁ : C)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012 ⊗ (a023ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁
        ((a012ᘁ : C) ◁ bendL (Iso.refl (a024ᘁ : C)) f3 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
      ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ a023 ⊗ a012) ◁ ((a023ᘁ : C) ◁
        bendL (Iso.refl (a034ᘁ : C)) f1 ≫ ε_ a023 (a023ᘁ : C)) ⊗≫
      ((a013ᘁ : C) ◁ bendL (Iso.refl (a123ᘁ : C)) g4 ≫ ε_ a013 (a013ᘁ : C))) =
    catTrace (a034 ◁ g4 ≫ (α_ _ _ _).inv ≫ (β_ a034 a123).hom ▷ a013 ≫
      (α_ _ _ _).hom ≫ a123 ◁ g2 ≫ (α_ _ _ _).inv ≫
      (β_ a134 a123).inv ▷ a014 ≫ g0 ▷ a014 ≫ (α_ _ _ _).hom ≫
      a234 ◁ f3 ≫ (α_ _ _ _).inv ≫ f1 ▷ a012 ≫ (α_ _ _ _).hom) := by
  refine Eq.trans ?_ (positive_contraction g4 g2 g0 f3 f1)
  rw [positive_passes]
  monoidal

end Canon.CraneYetter
