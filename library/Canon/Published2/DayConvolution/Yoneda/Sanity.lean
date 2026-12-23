import Canon.Published2.DayConvolution.Yoneda
import Canon.Lemmas.CategoryTheory.Linear.GradedLine

/-!
# Tests of the Day convolution of representable presheaves

The product of two identities is the identity, and the Day convolution of morphisms of representable
presheaves is their tensor product. Over the graded lines the Day convolution of the presheaves
represented by lines of degrees `a` and `b` is nonzero in degree `a + b` only.
-/

namespace Published2.DayConvolution.YonedaSanity

universe v u

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule GradedLine)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The product of two morphisms is their tensor product. -/
theorem tmul_ofYoneda {A B X Y : C} (a : ((yonedaModule k C).obj A).obj.obj (op X))
    (b : ((yonedaModule k C).obj B).obj.obj (op Y)) :
    tmul (ofYoneda A B) a b = ofHom (toHom a ⊗ₘ toHom b) :=
  (isBilinear_tensorHom A B).natTrans_tmul a b

/-- The product of the two identities is the identity. -/
theorem tmul_id_id (A B : C) :
    toHom (tmul (ofYoneda (k := k) A B) (ofHom (𝟙 A)) (ofHom (𝟙 B))) = 𝟙 (A ⊗ B) := by
  rw [tmul_ofYoneda]
  exact id_tensorHom_id A B

/-- The Day convolution of two morphisms of representable presheaves is the tensor product. -/
theorem map_ofYoneda {A B A' B' : C} (a : A ⟶ A') (b : B ⟶ B') :
    map (ofYoneda A B) (ofYoneda A' B') ((yonedaModule k C).map a) ((yonedaModule k C).map b) =
      (yonedaModule k C).map (a ⊗ₘ b) :=
  hom_ext _ fun X Y f g => by
    rw [ap_map, tmul_ofYoneda, tmul_ofYoneda]
    exact congrArg ofHom (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Over the graded lines the Day convolution of the presheaves represented by lines of degrees `a` and
`b` has a nonzero element in degree `n` only if `n` is `a + b`, and then it has one. -/
theorem exists_ne_zero_iff [Nontrivial k] {q : kˣ} (A B X : GradedLine q) :
    (∃ x : (ofYoneda (k := k) A B).obj.obj.obj (op X), x ≠ 0) ↔ X.deg = A.deg + B.deg := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨(GradedLine.isoOfUnit 1 h : X ≅ A ⊗ B).hom, fun h0 => ?_⟩⟩
  · by_contra h
    exact hx (GradedLine.hom_ext (GradedLine.scalar_eq_zero (toHom x) h))
  · exact one_ne_zero (Units.val_one.symm.trans (congrArg GradedLine.scalar h0))

end Published2.DayConvolution.YonedaSanity
