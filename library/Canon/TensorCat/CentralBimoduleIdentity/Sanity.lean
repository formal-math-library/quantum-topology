import Canon.Lemmas.CategoryTheory.Linear.GradedLineExact
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.IdentityClosed
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.CentralBimoduleIdentity
import Canon.TensorCat.DrinfeldCenter.Embedding.Sanity
import Mathlib.Tactic.NormNum

/-!
# Tests for the identity monoidal bimodule

For a linear braided monoidal category `B` the identity bimodule has `B` as its carrier; its
functor sends `(a, b)` to `a ⊗ b` and restricts on the two factors to the embeddings
`(a, c_{-,a}⁻¹)` and `(b, c_{b,-})` of `B` into its centre, and its
tensorator exchanges the two middle factors by the braiding. The two restrictions agree at an
object exactly when it is transparent; for the graded lines with braiding `2 ^ (m n)` they
differ at the line of degree one. The bimodule is closed for the semion category, a nondegenerate
braided fusion category, and not for super vector spaces, a symmetric one.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory

universe w v u

section General

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B]
  [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)]

/-- The carrier of the identity bimodule is the category itself. -/
theorem identity_carrier : (identity B).carrier = B :=
  rfl

/-- The carrier of the identity bimodule is not trivial unless the category is. -/
theorem subsingleton_of_subsingleton_identity (h : Subsingleton (identity B).carrier) :
    Subsingleton B :=
  h

/-- Every object of the bimodule is, up to isomorphism, the underlying object of a value of the
functor at the second factor. So the carrier is not larger than the category, as its centre is. -/
theorem exists_iso_forget_identity_obj (X : (identity B).carrier) :
    ∃ b : B, Nonempty ((DrinfeldCenter.forget (identity B).carrier).obj
      ((identity B).functor.obj (𝟙_ B, b)) ≅ X) :=
  ⟨X, ⟨MonoidalCategory.leftUnitor (C := B.carrier) X⟩⟩

/-- The underlying object of the value at `(a, b)` is `a ⊗ b`. -/
theorem forget_identity_obj (a b : B) :
    (DrinfeldCenter.forget B.carrier).obj ((identity B).functor.obj (a, b)) = a ⊗ b :=
  rfl

/-- The underlying morphism of the value at `(f, g)` is `f ⊗ g`. -/
theorem forget_identity_map {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (DrinfeldCenter.forget B.carrier).map ((identity B).functor.map (Prod.mkHom f g)) = f ⊗ₘ g :=
  rfl

/-- The half-braiding of the value at `(a, b)` at `U` is made of `c_{b,U}` and `c_{U,a}⁻¹`. -/
theorem halfBraiding_identity_obj (a b U : B) :
    (DrinfeldCenter.halfBraiding ((identity B).functor.obj (a, b)) U).hom =
      (α_ a b U).hom ≫ a ◁ (β_ b U).hom ≫ (α_ a U b).inv ≫ (β_ U a).inv ▷ b ≫
        (α_ U a b).hom :=
  DrinfeldCenter.halfBraiding_tensorObj ((DrinfeldCenter.ofReverseBraided B.carrier).obj a)
    ((DrinfeldCenter.ofBraided B.carrier).obj b) U

/-- The tensorator exchanges the two middle factors by the braiding. -/
theorem forget_identity_tensorator (a a' b b' : B) :
    (DrinfeldCenter.forget B.carrier).map
        (Functor.LaxMonoidal.μ (identity B).functor (a, b) (a', b')) = tensorμ a b a' b' := by
  change (DrinfeldCenter.forget B.carrier).map
    (tensorμ ((DrinfeldCenter.ofReverseBraided B.carrier).obj a)
        ((DrinfeldCenter.ofBraided B.carrier).obj b)
        ((DrinfeldCenter.ofReverseBraided B.carrier).obj a')
        ((DrinfeldCenter.ofBraided B.carrier).obj b') ≫
      (Functor.LaxMonoidal.μ (DrinfeldCenter.ofReverseBraided B.carrier) a a' ⊗ₘ
        Functor.LaxMonoidal.μ (DrinfeldCenter.ofBraided B.carrier) b b')) = _
  simp only [tensorμ, Functor.map_comp, DrinfeldCenter.forget_map_associator_inv,
    DrinfeldCenter.forget_map_associator_hom, DrinfeldCenter.forget_map_whiskerLeft,
    DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_tensorHom]
  refine (congrArg (_ ≫ ·) ((congrArg₂ (· ⊗ₘ ·) (?_ : _ = 𝟙 (a ⊗ a'))
    (?_ : _ = 𝟙 (b ⊗ b'))).trans (MonoidalCategory.id_tensorHom_id _ _))).trans
      ((Category.comp_id _).trans ?_) <;> rfl

/-- The restriction of the functor to the first factor is `a ↦ (a, c_{-,a}⁻¹)`. -/
def leftIso (a : B) :
    (identity B).functor.obj (a, 𝟙_ B) ≅ (DrinfeldCenter.ofReverseBraided B.carrier).obj a :=
  show (DrinfeldCenter.ofReverseBraided B.carrier).obj a ⊗
      (DrinfeldCenter.ofBraided B.carrier).obj (𝟙_ B) ≅
        (DrinfeldCenter.ofReverseBraided B.carrier).obj a from
    whiskerLeftIso _ (eqToIso (DrinfeldCenter.ofBraided_obj_unit B.carrier)) ≪≫ ρ_ _

/-- The restriction of the functor to the second factor is `b ↦ (b, c_{b,-})`. -/
def rightIso (b : B) :
    (identity B).functor.obj (𝟙_ B, b) ≅ (DrinfeldCenter.ofBraided B.carrier).obj b :=
  show (DrinfeldCenter.ofReverseBraided B.carrier).obj (𝟙_ B) ⊗
      (DrinfeldCenter.ofBraided B.carrier).obj b ≅
        (DrinfeldCenter.ofBraided B.carrier).obj b from
    whiskerRightIso (eqToIso (DrinfeldCenter.ofReverseBraided_obj_unit B.carrier)) _ ≪≫ λ_ _

/-- The restriction to the first factor is the embedding for the reversed braiding. -/
theorem nonempty_leftIso (a : B) : Nonempty ((identity B).functor.obj (a, 𝟙_ B) ≅
    (DrinfeldCenter.ofReverseBraided B.carrier).obj a) :=
  ⟨leftIso B a⟩

/-- The two restrictions agree at an object exactly when it is transparent. -/
theorem nonempty_iso_left_right_iff (X : B) :
    Nonempty ((identity B).functor.obj (X, 𝟙_ B) ≅ (identity B).functor.obj (𝟙_ B, X)) ↔
      ∀ U : B, (β_ X U).hom ≫ (β_ U X).hom = 𝟙 (X ⊗ U) := by
  rw [← DrinfeldCenter.nonempty_iso_ofBraided_ofReverseBraided_iff B.carrier X]
  exact ⟨fun ⟨e⟩ => ⟨(rightIso B X).symm ≪≫ e.symm ≪≫ leftIso B X⟩,
    fun ⟨e⟩ => ⟨leftIso B X ≪≫ e.symm ≪≫ (rightIso B X).symm⟩⟩

end General

section GradedLines

open CategoryTheory.Linear

/-- The graded lines over the rational numbers with braiding `2 ^ (m n)`. -/
def twoLines : LinearMonoidalCat.{0, 0, 0} ℚ where
  carrier := GradedLine (Units.mk0 (2 : ℚ) two_ne_zero)

instance : BraidedCategory twoLines :=
  inferInstanceAs (BraidedCategory (GradedLine (Units.mk0 (2 : ℚ) two_ne_zero)))

instance (X : twoLines) : Limits.PreservesFiniteColimits (tensorLeft X) :=
  GradedLine.preservesFiniteColimits_tensorLeft X

/-- The two restrictions of the identity bimodule of the graded lines differ at the line of
degree one. -/
theorem isEmpty_iso_left_right_twoLines :
    IsEmpty ((identity twoLines).functor.obj (⟨1⟩, 𝟙_ twoLines) ≅
      (identity twoLines).functor.obj (𝟙_ twoLines, ⟨1⟩)) := by
  refine ⟨fun e => ?_⟩
  have h := (nonempty_iso_left_right_iff twoLines ⟨1⟩).mp ⟨e⟩ ⟨1⟩
  have h1 := GradedLine.braiding_comp_braiding_eq_id_iff.mp h
  have h2 := congrArg Units.val h1
  norm_num at h2

end GradedLines

section Closed

open groupCohomology VecG

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- The semion category. -/
abbrev semionLines :=
  ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) } : LinearMonoidalCat.{0} ℂ)

/-- The source's example: the identity bimodule of a nondegenerate category is closed, here the
semion category with the reversed braiding. -/
theorem isClosed_identity_semion :
    letI : BraidedCategory semionLines.carrier := reverseBraiding semionLines.carrier
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion ℂ (C := semionLines.carrier)
    IsClosed (identity semionLines) :=
  isClosed_identity_of_isModular semionLines (by
    rw [pivotalTwist_eq_twist]
    exact isModular_semion)

/-- The identity bimodule of a degenerate category is not closed, here super vector spaces. -/
theorem not_isClosed_identity_sVec :
    letI : BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
      reverseBraiding _
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion ℂ
      (C := VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))
    ¬ IsClosed (identity
      ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) } :
        LinearMonoidalCat.{0} ℂ)) :=
  not_isClosed_identity_of_mugerCenter
    ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) } :
      LinearMonoidalCat.{0} ℂ)
    (X := single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1))
    (by rw [mugerCenter_sVec]; trivial) (id_single_ne_zero _)
    (subsingleton_hom_single_unit (by decide)) id_tensorUnit_ne_zero

end Closed

end TensorCat.CentralBimodule

end
