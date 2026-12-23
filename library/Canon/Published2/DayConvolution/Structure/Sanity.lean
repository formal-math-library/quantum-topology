import Canon.Published2.DayConvolution.Structure
import Canon.Lemmas.CategoryTheory.Linear.GradedLine
import Canon.Lemmas.Links2.DayConvolution.Coherence
import Canon.Published2.DayConvolution.Yoneda.Sanity

/-!
# Tests of the structure isomorphisms of Day convolution

On representable presheaves the structure isomorphisms are the images of those of the base category.
-/

namespace Published2.DayConvolution.StructureSanity

universe v u

open CategoryTheory MonoidalCategory Opposite YonedaSanity
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule GradedLine)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- On representable presheaves the left unitor is the image of the left unitor of the base. -/
theorem leftUnitor_ofYoneda (A : C) :
    (leftUnitor (ofYoneda (k := k) (𝟙_ C) A)).hom = (yonedaModule k C).map (λ_ A).hom :=
  hom_ext _ fun X Y u f => by
    rw [ap_leftUnitor, tmul_ofYoneda]
    refine congrArg ofHom ?_
    change (toHom u ▷ Y ≫ (λ_ Y).hom) ≫ toHom f = (toHom u ⊗ₘ toHom f) ≫ (λ_ A).hom
    simp [tensorHom_def]

/-- On representable presheaves the right unitor is the image of the right unitor of the base. -/
theorem rightUnitor_ofYoneda (A : C) :
    (rightUnitor (ofYoneda (k := k) A (𝟙_ C))).hom = (yonedaModule k C).map (ρ_ A).hom :=
  hom_ext _ fun X Y f u => by
    rw [ap_rightUnitor, tmul_ofYoneda]
    refine congrArg ofHom ?_
    change (X ◁ toHom u ≫ (ρ_ X).hom) ≫ toHom f = (toHom f ⊗ₘ toHom u) ≫ (ρ_ A).hom
    simp [tensorHom_def']

/-- On representable presheaves the associator is the image of the associator of the base. -/
theorem associator_ofYoneda (A B D : C) :
    (associator (ofYoneda (k := k) A B) (ofYoneda (A ⊗ B) D) (ofYoneda B D)
      (ofYoneda A (B ⊗ D))).hom = (yonedaModule k C).map (α_ A B D).hom :=
  hom_ext_left (ofYoneda A B) (ofYoneda (A ⊗ B) D) fun _ _ _ f g h =>
    (ap_associator (ofYoneda A B) (ofYoneda (A ⊗ B) D) (ofYoneda B D) (ofYoneda A (B ⊗ D))
      f g h).trans (congrArg ofHom
        (MonoidalCategory.associator_naturality (toHom f) (toHom g) (toHom h)).symm)

/-- On representable presheaves the braiding is the image of the braiding of the base. -/
theorem braiding_ofYoneda [BraidedCategory C] (A B : C) :
    (braiding (ofYoneda (k := k) A B) (ofYoneda B A)).hom = (yonedaModule k C).map (β_ A B).hom :=
  hom_ext _ fun X Y f g => by
    rw [ap_braiding, tmul_ofYoneda, tmul_ofYoneda]
    exact congrArg ofHom (BraidedCategory.braiding_naturality _ _).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If the base is symmetric, so is the braiding. -/
theorem braiding_hom_comp_hom [SymmetricCategory C] {F G : LeftModule k C}
    (d : DayConvolution k F G) (d' : DayConvolution k G F) :
    (braiding d d').hom ≫ (braiding d' d).hom = 𝟙 d.obj :=
  hom_ext d fun _ _ _ _ => by
    rw [ap_comp, ap_braiding, ap_res, ap_braiding, ← res_comp, SymmetricCategory.symmetry, res_id,
      ap_id]

/-- Over the graded lines with the braiding `q ^ (a * b)` the braiding of the presheaf represented by
the line of degree one with itself is no symmetry, unless the square of `q` is one. -/
theorem braiding_hom_comp_hom_gradedLine {q : kˣ} {A : GradedLine q} (hA : A = ⟨1⟩) :
    (braiding (ofYoneda (k := k) A A) (ofYoneda A A)).hom ≫
      (braiding (ofYoneda (k := k) A A) (ofYoneda A A)).hom = 𝟙 _ ↔ q * q = 1 := by
  subst hA
  rw [← GradedLine.braiding_comp_braiding_eq_id_iff, braiding_ofYoneda]
  refine ⟨fun h => (congrArg (· ≫ (β_ _ _).hom) (Category.id_comp _)).symm.trans
    (congrArg (fun a => toHom (ap a (ofHom (𝟙 _)))) h), fun h => ?_⟩
  refine ((yonedaModule k (GradedLine q)).map_comp _ _).symm.trans ?_
  rw [h]
  exact (yonedaModule k (GradedLine q)).map_id _

end Published2.DayConvolution.StructureSanity
