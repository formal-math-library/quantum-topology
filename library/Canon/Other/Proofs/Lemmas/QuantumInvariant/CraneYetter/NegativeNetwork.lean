import Canon.Other.Proofs.Lemmas.Category.BraidingEvaluation
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Zigzag

/-!
# The network of a negative block

The slices of the block of a negative 4-simplex, closed by five morphisms bent down to
functionals, contract to the trace of the network of the simplex.

## Main result

* `Canon.CraneYetter.negative_network`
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
private theorem braiding_inv_slide (W Z : C) :
    (β_ W (Zᘁ : C)).inv ▷ Z ≫ (α_ W (Zᘁ : C) Z).hom ≫ W ◁ ε_ Z (Zᘁ : C) ≫ (ρ_ W).hom =
      𝟙 (((Zᘁ : C) ⊗ W) ⊗ Z) ⊗≫ (Zᘁ : C) ◁ (β_ W Z).hom ⊗≫ ε_ Z (Zᘁ : C) ▷ W ⊗≫ 𝟙 W := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ W (Zᘁ : C)).inv ▷ Z ≫ (α_ W (Zᘁ : C) Z).hom ≫ W ◁ ε_ Z (Zᘁ : C)) ⊗≫
      𝟙 W := by monoidal
    _ = _ := by rw [braiding_inv_evaluation_slide]; monoidal

private theorem negative_inner_upper (g1 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g3 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f0 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f2 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f4 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    𝟙 (((a123ᘁ : C) ⊗ a123) ⊗ a013) ⊗≫
      (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
      (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
        a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷ (a234 ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
        (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234) ◁ η_ a024 (a024ᘁ : C) ▷
        ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a024) ◁ η_ a012 (a012ᘁ : C) ▷
        ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234) ◁ η_ a124 (a124ᘁ : C) ▷ (a024 ⊗
        a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
      (β_ ((a034ᘁ : C) ⊗ a134) (a123ᘁ : C)).inv ▷ ((a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗ (a124ᘁ : C) ⊗
        a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134) ◁ η_ a014 (a014ᘁ : C) ▷ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗
        (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a014ᘁ : C)) ◁ ((a123ᘁ : C) ◁
        bendL (Iso.refl (a134ᘁ : C)) f0 ≫ ε_ a123 (a123ᘁ : C)) ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗
          (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a014ᘁ : C) ◁ bendL (Iso.refl (a124ᘁ : C)) g3 ≫
        ε_ a014 (a014ᘁ : C)) ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
        bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
        ε_ a012 (a012ᘁ : C)) ⊗≫
      bendL (Iso.refl (a034ᘁ : C)) f2 =
      𝟙 (((a123ᘁ : C) ⊗ a123) ⊗ a013) ⊗≫
          (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
          ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
            a123 ⊗ a013) ⊗≫
          ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ (𝟙 (𝟙_ C) ⊗≫ η_ a024 (a024ᘁ : C) ⊗≫ a024 ◁
            η_ a012 (a012ᘁ : C) ▷ (a024ᘁ : C) ⊗≫ 𝟙 ((a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗
              (a024ᘁ : C))) ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
          ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ ((λ_ (a024 ⊗ a012)).inv ≫ η_ a124 (a124ᘁ : C) ▷
            (a024 ⊗ a012) ≫ (α_ _ _ _).hom ≫ a124 ◁ bendL (Iso.refl (a124ᘁ : C)) g3) ▷
              ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
                a013) ⊗≫
          ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ▷
                ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
                  a013) ⊗≫
          ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
            bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗
              a013) ⊗≫
          ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
            ε_ a012 (a012ᘁ : C)) ⊗≫
          bendL (Iso.refl (a034ᘁ : C)) f2 := by
  let E₂ : 𝟙_ C ⟶ (a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) :=
    𝟙 _ ⊗≫ η_ a024 (a024ᘁ : C) ⊗≫ a024 ◁ η_ a012 (a012ᘁ : C) ▷ (a024ᘁ : C) ⊗≫ 𝟙 _
  let E : 𝟙_ C ⟶ (a124 ⊗ (a124ᘁ : C)) ⊗ (a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) :=
    E₂ ⊗≫ η_ a124 (a124ᘁ : C) ▷ ((a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C)) ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ (η_ a134 (a134ᘁ : C) ▷ (a234 ⊗ ((a234ᘁ : C) ⊗ a034 ⊗
          a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013)) ≫ (a134 ⊗ (a134ᘁ : C)) ◁ a234 ◁
          (𝟙 _ ⊗≫ E ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013))) ⊗≫
        (β_ ((a034ᘁ : C) ⊗ a134) (a123ᘁ : C)).inv ▷ ((a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗ (a124ᘁ : C) ⊗
          a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
            a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134) ◁ (η_ a014 (a014ᘁ : C) ▷ ((((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗
          a124)) ⊗ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
            a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013)) ≫
          (a014 ⊗ (a014ᘁ : C)) ◁ (((a123ᘁ : C) ◁ bendL (Iso.refl (a134ᘁ : C)) f0 ≫
            ε_ a123 (a123ᘁ : C)) ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
              (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013))) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a014ᘁ : C) ◁ bendL (Iso.refl (a124ᘁ : C)) g3 ≫
          ε_ a014 (a014ᘁ : C)) ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
            (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
          bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
          ε_ a012 (a012ᘁ : C)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      simp only [E, E₂]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ E ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷ (a234 ⊗ a124 ⊗ (a124ᘁ : C) ⊗ a024 ⊗
          a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
            a013) ⊗≫
        ((β_ ((a034ᘁ : C) ⊗ a134) (a123ᘁ : C)).inv ▷ ((a134ᘁ : C) ⊗ a234 ⊗ a124) ≫
          (((a034ᘁ : C) ⊗ a134) ⊗ (a123ᘁ : C)) ◁ bendL (Iso.refl (a134ᘁ : C)) f0) ▷
            ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗
              a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134) ◁ ε_ a123 (a123ᘁ : C) ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗
          (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134) ◁ ((λ_ ((a124ᘁ : C) ⊗ a024 ⊗ a012)).inv ≫ η_ a014 (a014ᘁ : C) ▷
          ((a124ᘁ : C) ⊗ a024 ⊗ a012) ≫ (α_ _ _ _).hom ≫ a014 ◁ ((a014ᘁ : C) ◁
            bendL (Iso.refl (a124ᘁ : C)) g3 ≫ ε_ a014 (a014ᘁ : C)) ≫ (ρ_ a014).hom) ▷
              ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
                a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
          bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
          ε_ a012 (a012ᘁ : C)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [← whisker_exchange (η_ a134 (a134ᘁ : C)), ← whisker_exchange (η_ a014 (a014ᘁ : C))]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ E ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷ (a234 ⊗ a124 ⊗ (a124ᘁ : C) ⊗ a024 ⊗
          a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
            a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134) ◁ bendL (Iso.refl (a134ᘁ : C)) f0 ▷ ((a124ᘁ : C) ⊗
          a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
            a123 ⊗ a013) ⊗≫
        ((β_ ((a034ᘁ : C) ⊗ a134) (a123ᘁ : C)).inv ▷ a123 ≫ (α_ _ _ _).hom ≫
          ((a034ᘁ : C) ⊗ a134) ◁ ε_ a123 (a123ᘁ : C) ≫ (ρ_ ((a034ᘁ : C) ⊗ a134)).hom) ▷
            ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗
              a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134) ◁ bendL (Iso.refl (a124ᘁ : C)) g3 ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
          bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
          ε_ a012 (a012ᘁ : C)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [cup_comp_functional, ← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ E ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (((λ_ (a234 ⊗ a124)).inv ≫ η_ a134 (a134ᘁ : C) ▷ (a234 ⊗
          a124) ≫ (α_ _ _ _).hom ≫ a134 ◁ bendL (Iso.refl (a134ᘁ : C)) f0) ≫
            (β_ a134 a123).hom) ⊗≫
          (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
          ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷
            ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗
              a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134) ◁ bendL (Iso.refl (a124ᘁ : C)) g3 ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
          bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
          ε_ a012 (a012ᘁ : C)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [braiding_inv_slide, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ E ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
        (((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫ (β_ (a034ᘁ : C) a123).hom ▷
          a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫ ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗
            a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012) ≫ ((a034ᘁ : C) ⊗
              a134) ◁ bendL (Iso.refl (a124ᘁ : C)) g3) ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
                (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
          bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
          ε_ a012 (a012ᘁ : C)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [cup_comp_bendL]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [E]
      monoidal

private theorem negative_inner_lower (g1 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g3 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f0 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f2 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f4 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    𝟙 (((a123ᘁ : C) ⊗ a123) ⊗ a013) ⊗≫
          (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
          (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
          ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
            a123 ⊗ a013) ⊗≫
          ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ (𝟙 (𝟙_ C) ⊗≫ η_ a024 (a024ᘁ : C) ⊗≫ a024 ◁
            η_ a012 (a012ᘁ : C) ▷ (a024ᘁ : C) ⊗≫ 𝟙 ((a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗
              (a024ᘁ : C))) ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
          ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ ((λ_ (a024 ⊗ a012)).inv ≫ η_ a124 (a124ᘁ : C) ▷
            (a024 ⊗ a012) ≫ (α_ _ _ _).hom ≫ a124 ◁ bendL (Iso.refl (a124ᘁ : C)) g3) ▷
              ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
                a013) ⊗≫
          ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ▷
                ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
                  a013) ⊗≫
          ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
            bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗
              a013) ⊗≫
          ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
            ε_ a012 (a012ᘁ : C)) ⊗≫
          bendL (Iso.refl (a034ᘁ : C)) f2 =
      𝟙 _ ⊗≫ (a123ᘁ : C) ◁ (f4 ≫ leftPartialTrace a034 ((α_ a034 a023 a012).inv ≫ g1 ▷ a012 ≫
        (α_ a234 a024 a012).hom ≫ a234 ◁ g3 ≫ (α_ a234 a124 a014).inv ≫ f0 ▷ a014 ≫
          (β_ a134 a123).hom ▷ a014 ≫ (α_ a123 a134 a014).hom ≫ a123 ◁ f2 ≫
            (α_ a123 a034 a013).inv ≫ (β_ a034 a123).inv ▷ a013 ≫ (α_ a034 a123 a013).hom)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ a013 ⊗≫ 𝟙 a013 := by
  let E₂ : 𝟙_ C ⟶ (a024 ⊗ a012) ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) :=
    𝟙 _ ⊗≫ η_ a024 (a024ᘁ : C) ⊗≫ a024 ◁ η_ a012 (a012ᘁ : C) ▷ (a024ᘁ : C) ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ a234 ◁ E₂ ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
        ((𝟙 ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ⊗≫ ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗
          a234) ◁ g3 ⊗≫ ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ⊗≫
                𝟙 ((a034ᘁ : C) ⊗ a134 ⊗ a014)) ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
                  a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ≫
          ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ (𝟙 _ ⊗≫
            (a012ᘁ : C) ◁ ((a024ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g1 ≫
              ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫ ε_ a012 (a012ᘁ : C)))) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [cup_comp_bendL]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ η_ a024 (a024ᘁ : C) ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ (η_ a012 (a012ᘁ : C) ▷ (((a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023) ⊗ ((a023ᘁ : C) ⊗ a123 ⊗ a013)) ≫
          (a012 ⊗ (a012ᘁ : C)) ◁ (((a024ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g1 ≫
            ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013))) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ◁ ((a012ᘁ : C) ◁
          bendL (Iso.refl (a023ᘁ : C)) f4 ≫ ε_ a012 (a012ᘁ : C)) ⊗≫
        (𝟙 ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ⊗≫ ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗
          a234) ◁ g3 ⊗≫ ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ⊗≫
                𝟙 ((a034ᘁ : C) ⊗ a134 ⊗ a014)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [← whisker_exchange]
      simp only [E₂]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ ((λ_ ((a234ᘁ : C) ⊗ a034 ⊗ a023)).inv ≫
          η_ a024 (a024ᘁ : C) ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023) ≫ (α_ _ _ _).hom ≫ a024 ◁
            ((a024ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ≫
              (ρ_ a024).hom) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ ((λ_ ((a023ᘁ : C) ⊗ a123 ⊗ a013)).inv ≫
          η_ a012 (a012ᘁ : C) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ≫ (α_ _ _ _).hom ≫ a012 ◁
            ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫ ε_ a012 (a012ᘁ : C)) ≫
              (ρ_ a012).hom) ⊗≫
        (𝟙 ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ⊗≫ ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗
          a234) ◁ g3 ⊗≫ ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ⊗≫
                𝟙 ((a034ᘁ : C) ⊗ a134 ⊗ a014)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ ((λ_ (a034 ⊗ a023)).inv ≫ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗
          a023) ≫ (α_ _ _ _).hom ≫ a234 ◁ bendL (Iso.refl (a234ᘁ : C)) g1) ▷ ((a023ᘁ : C) ⊗
            a123 ⊗ a013) ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ⊗≫
        (𝟙 ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ⊗≫ ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗
          a234) ◁ g3 ⊗≫ ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ⊗≫
                𝟙 ((a034ᘁ : C) ⊗ a134 ⊗ a014)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [cup_comp_functional, cup_comp_functional]
      monoidal
    _ = 𝟙 _ ⊗≫
        (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        (a123ᘁ : C) ◁ ((𝟙 a023 ⊗≫ pivotalCoevaluation a034 ▷ a023 ⊗≫ (a034ᘁ : C) ◁ g1 ⊗≫
          𝟙 ((a034ᘁ : C) ⊗ a234 ⊗ a024)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ≫
          ((a034ᘁ : C) ⊗ a234 ⊗ a024) ◁ bendL (Iso.refl (a023ᘁ : C)) f4) ⊗≫
        (𝟙 ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234 ⊗ a024 ⊗ a012) ⊗≫ ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗
          a234) ◁ g3 ⊗≫ ((a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫
            (β_ (a034ᘁ : C) a123).hom ▷ a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ⊗≫
              ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134) ⊗≫ 𝟙 ((a034ᘁ : C) ⊗ a134)) ▷ a014 ⊗≫
                𝟙 ((a034ᘁ : C) ⊗ a134 ⊗ a014)) ⊗≫
        bendL (Iso.refl (a034ᘁ : C)) f2 := by
      rw [cup_comp_bendL]
      monoidal
    _ = 𝟙 _ ⊗≫ (a123ᘁ : C) ◁ ((λ_ (a123 ⊗ a013)).inv ≫ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ≫
      (α_ _ _ _).hom ≫ a023 ◁ bendL (Iso.refl (a023ᘁ : C)) f4) ⊗≫
        (a123ᘁ : C) ◁ (𝟙 a023 ⊗≫ pivotalCoevaluation a034 ▷ a023 ⊗≫ (a034ᘁ : C) ◁ g1 ⊗≫
          𝟙 ((a034ᘁ : C) ⊗ a234 ⊗ a024)) ▷ a012 ⊗≫
        ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a234) ◁ g3 ⊗≫
        (a123ᘁ : C) ◁ ((a034ᘁ : C) ◁ (f0 ≫ (β_ a134 a123).hom) ⊗≫ (β_ (a034ᘁ : C) a123).hom ▷
          a134 ⊗≫ 𝟙 (a123 ⊗ (a034ᘁ : C) ⊗ a134)) ▷ a014 ⊗≫
        (ε_ a123 (a123ᘁ : C) ▷ ((a034ᘁ : C) ⊗ a134 ⊗ a014) ≫ 𝟙_ C ◁
          bendL (Iso.refl (a034ᘁ : C)) f2) ⊗≫ 𝟙 a013 := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (a123ᘁ : C) ◁ (f4 ⊗≫
        pivotalCoevaluation a034 ▷ (a023 ⊗ a012) ⊗≫
        (a034ᘁ : C) ◁ (g1 ▷ a012 ⊗≫ a234 ◁ g3 ⊗≫ (f0 ≫ (β_ a134 a123).hom) ▷ a014) ⊗≫
        ((β_ (a034ᘁ : C) a123).hom ▷ (a134 ⊗ a014) ≫ (a123 ⊗ (a034ᘁ : C)) ◁ f2) ⊗≫
        a123 ◁ ε_ a034 (a034ᘁ : C) ▷ a013 ⊗≫ 𝟙 (a123 ⊗ a013)) ⊗≫ ε_ a123 (a123ᘁ : C) ▷ a013 ⊗≫
          𝟙 a013 := by
      rw [cup_comp_bendL, ← whisker_exchange]
      simp only [bendL, capL, Iso.refl_hom, id_whiskerRight, Category.id_comp]
      monoidal
    _ = 𝟙 _ ⊗≫ (a123ᘁ : C) ◁ (f4 ⊗≫
        pivotalCoevaluation a034 ▷ (a023 ⊗ a012) ⊗≫
        (a034ᘁ : C) ◁ (g1 ▷ a012 ⊗≫ a234 ◁ g3 ⊗≫ (f0 ≫ (β_ a134 a123).hom) ▷ a014 ⊗≫ a123 ◁ f2) ⊗≫
        ((β_ (a034ᘁ : C) a123).hom ▷ a034 ⊗≫ a123 ◁ ε_ a034 (a034ᘁ : C) ⊗≫ 𝟙 a123) ▷ a013 ⊗≫
          𝟙 (a123 ⊗ a013)) ⊗≫ ε_ a123 (a123ᘁ : C) ▷ a013 ⊗≫ 𝟙 a013 := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [braiding_slide, leftPartialTrace_eq]
      monoidal


private theorem negative_contraction (g1 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g3 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f0 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f2 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f4 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    𝟙 (𝟙_ C) ⊗≫ pivotalCoevaluation a013 ⊗≫
      (a013ᘁ : C) ◁ pivotalCoevaluation a123 ▷ a013 ⊗≫
      (a013ᘁ : C) ◁ (𝟙 (((a123ᘁ : C) ⊗ a123) ⊗ a013) ⊗≫
      (a123ᘁ : C) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
      (a123ᘁ : C) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
        a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷ (a234 ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
        (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234) ◁ η_ a024 (a024ᘁ : C) ▷
        ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a024) ◁ η_ a012 (a012ᘁ : C) ▷
        ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234) ◁ η_ a124 (a124ᘁ : C) ▷ (a024 ⊗
        a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
      (β_ ((a034ᘁ : C) ⊗ a134) (a123ᘁ : C)).inv ▷ ((a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗ (a124ᘁ : C) ⊗
        a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
          a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134) ◁ η_ a014 (a014ᘁ : C) ▷ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗
        (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a014ᘁ : C)) ◁ ((a123ᘁ : C) ◁
        bendL (Iso.refl (a134ᘁ : C)) f0 ≫ ε_ a123 (a123ᘁ : C)) ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗
          (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a014ᘁ : C) ◁ bendL (Iso.refl (a124ᘁ : C)) g3 ≫
        ε_ a014 (a014ᘁ : C)) ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ((a024ᘁ : C) ◁
        bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫
        ε_ a012 (a012ᘁ : C)) ⊗≫
      bendL (Iso.refl (a034ᘁ : C)) f2) ⊗≫ ε_ a013 (a013ᘁ : C) =
    catTrace ((α_ a034 a023 a012).inv ≫ g1 ▷ a012 ≫ (α_ a234 a024 a012).hom ≫
      a234 ◁ g3 ≫ (α_ a234 a124 a014).inv ≫ f0 ▷ a014 ≫ (β_ a134 a123).hom ▷ a014 ≫
      (α_ a123 a134 a014).hom ≫ a123 ◁ f2 ≫ (α_ a123 a034 a013).inv ≫
      (β_ a034 a123).inv ▷ a013 ≫ (α_ a034 a123 a013).hom ≫ a034 ◁ f4) := by
  set R : a034 ⊗ a023 ⊗ a012 ⟶ a034 ⊗ a123 ⊗ a013 := (α_ a034 a023 a012).inv ≫ g1 ▷ a012 ≫
      (α_ a234 a024 a012).hom ≫
      a234 ◁ g3 ≫ (α_ a234 a124 a014).inv ≫ f0 ▷ a014 ≫ (β_ a134 a123).hom ▷ a014 ≫
      (α_ a123 a134 a014).hom ≫ a123 ◁ f2 ≫ (α_ a123 a034 a013).inv ≫
      (β_ a034 a123).inv ▷ a013 ≫ (α_ a034 a123 a013).hom with hR
  rw [negative_inner_upper, negative_inner_lower, ← hR]
  calc
    _ = rightCatTrace (leftPartialTrace a123 (f4 ≫ leftPartialTrace a034 R)) := by
      generalize leftPartialTrace a034 R = L
      rw [rightCatTrace_eq_leftPartialTrace, leftPartialTrace_eq, leftPartialTrace_eq]
      monoidal
    _ = rightCatTrace (a034 ◁ f4 ≫ R) := by
      rw [← rightCatTrace_tensor_eq, rightCatTrace_tensor_eq (a034 ◁ f4 ≫ R),
        ← Category.comp_id (f4 ≫ leftPartialTrace a034 R), Category.assoc,
        ← leftPartialTrace_naturality]
      simp
    _ = _ := by
      rw [← IsSpherical.trace_eq, catTrace_comp_comm, hR]
      simp only [Category.assoc]

omit [RibbonCategory C] in
private theorem negative_passes (ψ2 : ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗
  a014) ⟶ 𝟙_ C) (ψ0 : ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124) ⟶ 𝟙_ C) (ψ3 : ((a014ᘁ : C) ⊗
    (a124ᘁ : C) ⊗ a024 ⊗ a012) ⟶ 𝟙_ C)
    (ψ1 : ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023) ⟶ 𝟙_ C) (ψ4 : ((a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗
      a123 ⊗ a013) ⟶ 𝟙_ C) :
    𝟙 (((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ⊗ (a014ᘁ : C) ⊗ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗
      a234 ⊗ a124) ⊗ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
        a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013)) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ (β_ (a014ᘁ : C) ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗
        a234 ⊗ a124)).hom ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗
        (a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012) ◁ (β_ (a012ᘁ : C) ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
          a034 ⊗ a023)).hom ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ψ2 ▷ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗ (a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗
        (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ψ0 ▷ ((a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
        (a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ψ3 ▷ ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ψ1 ▷ ((a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ψ4 =
    𝟙 (((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ⊗ (a014ᘁ : C) ⊗ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗
      a234 ⊗ a124) ⊗ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
        a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013)) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a014ᘁ : C)) ◁ ψ0 ▷ ((a124ᘁ : C) ⊗ a024 ⊗
        a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ψ3 ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
        (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a012ᘁ : C)) ◁ ψ1 ▷ ((a023ᘁ : C) ⊗ a123 ⊗
        a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ψ4 ⊗≫
      ψ2 := by
  calc
    _ = 𝟙 _ ⊗≫ ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ (β_ (a014ᘁ : C) ((a123ᘁ : C) ⊗
      (a134ᘁ : C) ⊗ a234 ⊗ a124)).hom ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗
        (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ⊗ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124) ⊗
        ((a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012)) ◁ (β_ (a012ᘁ : C) ((a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023)).hom ≫
        (𝟙 (((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ⊗ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗
          a124) ⊗ ((a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012)) ⊗≫ ψ2 ▷ ((a123ᘁ : C) ⊗
            (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗ (a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012) ⊗≫ ψ0 ▷
              ((a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012) ⊗≫ ψ3 ⊗≫ 𝟙 (𝟙_ C)) ▷ (((a024ᘁ : C) ⊗
                (a234ᘁ : C) ⊗ a034 ⊗ a023) ⊗ (a012ᘁ : C))) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ψ1 ▷ ((a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ4 := by monoidal
    _ = 𝟙 _ ⊗≫ (((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ ((β_ (a014ᘁ : C) ((a123ᘁ : C) ⊗
      (a134ᘁ : C) ⊗ a234 ⊗ a124)).hom ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗
        (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013)) ≫
        ψ2 ▷ ((((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124) ⊗ (a014ᘁ : C)) ⊗ ((a124ᘁ : C) ⊗ a024 ⊗
          a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
            a013))) ⊗≫
      ψ0 ▷ ((a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
        a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ3 ▷ ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((β_ (a012ᘁ : C) ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023)).hom ≫ ψ1 ▷ (a012ᘁ : C) ≫
        (λ_ (a012ᘁ : C)).hom) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ4 := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ψ2 ▷ (((a014ᘁ : C) ⊗ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124)) ⊗ ((a124ᘁ : C) ⊗
      a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗
        a123 ⊗ a013)) ⊗≫
      ((β_ (a014ᘁ : C) ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124)).hom ≫ ψ0 ▷ (a014ᘁ : C) ≫
        (λ_ (a014ᘁ : C)).hom) ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ3 ▷ ((a012ᘁ : C) ⊗
            (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((β_ (a012ᘁ : C) ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023)).hom ≫ ψ1 ▷ (a012ᘁ : C) ≫
        (λ_ (a012ᘁ : C)).hom) ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ4 := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (ψ2 ▷ (((a014ᘁ : C) ⊗ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124)) ⊗
      ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
        (a023ᘁ : C) ⊗ a123 ⊗ a013)) ≫
      𝟙_ C ◁ (𝟙 _ ⊗≫ (a014ᘁ : C) ◁ ψ0 ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗
        (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ3 ▷
          ((a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        (a012ᘁ : C) ◁ ψ1 ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫ ψ4)) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [braiding_comp_functional, braiding_comp_functional]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- The network of a negative block, closed by the maps of its tetrahedra, is the network of a
negative 4-simplex. -/
theorem negative_network (g1 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g3 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f0 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f2 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f4 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    𝟙 (𝟙_ C) ⊗≫
        pivotalCoevaluation a013 ⊗≫
        (a013ᘁ : C) ◁ pivotalCoevaluation a123 ▷ a013 ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C)) ◁ η_ a023 (a023ᘁ : C) ▷ (a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C)) ◁ pivotalCoevaluation a034 ▷ (a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
          a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a234 (a234ᘁ : C) ▷ (a034 ⊗ a023 ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ (a034ᘁ : C)) ◁ η_ a134 (a134ᘁ : C) ▷ (a234 ⊗ (a234ᘁ : C) ⊗
          a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234) ◁
          η_ a024 (a024ᘁ : C) ▷ ((a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a024) ◁
          η_ a012 (a012ᘁ : C) ▷ ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗
            a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a123ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ (a134ᘁ : C) ⊗ a234) ◁
          η_ a124 (a124ᘁ : C) ▷ (a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗
            a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        (a013ᘁ : C) ◁ (β_ ((a034ᘁ : C) ⊗ a134) (a123ᘁ : C)).inv ▷ ((a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗
          (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗
            (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
        ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134) ◁ η_ a014 (a014ᘁ : C) ▷ ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗
          a234 ⊗ a124 ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
            a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      (𝟙 (((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ⊗ (a014ᘁ : C) ⊗ ((a123ᘁ : C) ⊗
        (a134ᘁ : C) ⊗ a234 ⊗ a124) ⊗ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013)) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014) ◁ (β_ (a014ᘁ : C) ((a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗
        a234 ⊗ a124)).hom ▷ ((a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a012ᘁ : C) ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ⊗ (a034ᘁ : C) ⊗ a134 ⊗ a014 ⊗ (a123ᘁ : C) ⊗ (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗
        (a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012) ◁ (β_ (a012ᘁ : C) ((a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗
          a034 ⊗ a023)).hom ▷ ((a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a013ᘁ : C) ◁ bendL (Iso.refl (a034ᘁ : C)) f2 ≫ ε_ a013 (a013ᘁ : C)) ▷ ((a123ᘁ : C) ⊗
        (a134ᘁ : C) ⊗ a234 ⊗ a124 ⊗ (a014ᘁ : C) ⊗ (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a024ᘁ : C) ⊗
          (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a123ᘁ : C) ◁ bendL (Iso.refl (a134ᘁ : C)) f0 ≫ ε_ a123 (a123ᘁ : C)) ▷ ((a014ᘁ : C) ⊗
        (a124ᘁ : C) ⊗ a024 ⊗ a012 ⊗ (a024ᘁ : C) ⊗ (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a012ᘁ : C) ⊗
          (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a014ᘁ : C) ◁ bendL (Iso.refl (a124ᘁ : C)) g3 ≫ ε_ a014 (a014ᘁ : C)) ▷ ((a024ᘁ : C) ⊗
        (a234ᘁ : C) ⊗ a034 ⊗ a023 ⊗ (a012ᘁ : C) ⊗ (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a024ᘁ : C) ◁ bendL (Iso.refl (a234ᘁ : C)) g1 ≫ ε_ a024 (a024ᘁ : C)) ▷ ((a012ᘁ : C) ⊗
        (a023ᘁ : C) ⊗ a123 ⊗ a013) ⊗≫
      ((a012ᘁ : C) ◁ bendL (Iso.refl (a023ᘁ : C)) f4 ≫ ε_ a012 (a012ᘁ : C))) =
    catTrace ((α_ _ _ _).inv ≫ g1 ▷ a012 ≫ (α_ _ _ _).hom ≫
      a234 ◁ g3 ≫ (α_ _ _ _).inv ≫ f0 ▷ a014 ≫ (β_ a134 a123).hom ▷ a014 ≫
      (α_ _ _ _).hom ≫ a123 ◁ f2 ≫ (α_ _ _ _).inv ≫
      (β_ a034 a123).inv ▷ a013 ≫ (α_ _ _ _).hom ≫ a034 ◁ f4) := by
  refine Eq.trans ?_ (negative_contraction g1 g3 f0 f2 f4)
  rw [negative_passes]
  monoidal

end Canon.CraneYetter
