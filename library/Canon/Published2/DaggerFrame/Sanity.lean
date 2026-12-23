import Canon.Lemmas.TensorCat.CStarModels
import Canon.Published2.BimoduleForm.Frame.Sanity
import Canon.Published2.DaggerFrame
import Canon.Published3.TensorCat.MatDagger
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for frames in dagger categories

* Every morphism is expanded in a frame; so the morphisms from `P` to `X` are a finitely generated
  projective module over the endomorphisms of `P`.
* Over the one-dimensional space the frames of `ℂⁿ` are the rows of the matrices with orthonormal
  columns. Three vectors of the plane that form a frame are given.
* For a complex algebra with an involution, as a category with one object, the frames are those of
  the algebra as a Hilbert module over itself (`Published2.BimoduleForm.IsFrame`).
-/

namespace Published2.DaggerFrameTests

universe v u

open CategoryTheory TensorCat DaggerFrame DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] {P X : C}
  {ι : Type*} [Fintype ι] {f : ι → (P ⟶ X)}

/-- Every morphism to `X` is expanded in a frame of `X`. -/
theorem sum_comp (hf : IsFrame f) {Q : C} (g : Q ⟶ X) : ∑ i, (g ≫ dagger (f i)) ≫ f i = g := by
  simp_rw [Category.assoc, ← Preadditive.comp_sum]
  rw [hf, Category.comp_id]

/-- A frame generates the morphisms from `P` to `X` as a right module over the endomorphisms of
`P`. -/
theorem span_range (hf : IsFrame f) : Submodule.span (End P)ᵐᵒᵖ (Set.range f) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  rw [← sum_comp hf g]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (MulOpposite.op (g ≫ dagger (f i)) : (End P)ᵐᵒᵖ)
      (Submodule.subset_span ⟨i, rfl⟩)

/-- The morphisms from `P` to an object with a frame over `P` are a projective module. -/
theorem projective (hf : IsFrame f) : Module.Projective (End P)ᵐᵒᵖ (P ⟶ X) := by
  refine Module.Projective.of_split (M := ι → (End P)ᵐᵒᵖ)
    { toFun := fun g i => MulOpposite.op (g ≫ dagger (f i))
      map_add' := fun g h => funext fun i =>
        congrArg MulOpposite.op (Preadditive.add_comp _ _ _ g h _)
      map_smul' := fun a g => funext fun i =>
        congrArg MulOpposite.op (Category.assoc a.unop g (dagger (f i))) }
    (Fintype.linearCombination _ f) (LinearMap.ext fun g => ?_)
  exact (Fintype.linearCombination_apply _ _ _).trans (sum_comp hf g)

/-- One morphism is a frame exactly when it is a coisometry. -/
theorem isFrame_unit_iff {f : P ⟶ X} : IsFrame (fun _ : Unit => f) ↔ dagger f ≫ f = 𝟙 X := by
  simp [IsFrame]

end General

section Matrices

attribute [local instance] matCompletionLinear Published3.matDagger

/-- The coordinate space `ℂⁿ` in the category of matrices. -/
abbrev space (n : ℕ) : Mat_ (OneObject ℂ) := ⟨Fin n, fun _ => ⟨⟩⟩

/-- A morphism of coordinate spaces as a matrix. -/
def toMatrix (m n : ℕ) : (space m ⟶ space n) ≃+ Matrix (Fin m) (Fin n) ℂ where
  toFun f i j := OneObject.toElem (f i j)
  invFun A i j := A i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem toMatrix_comp {l m n : ℕ} (f : space l ⟶ space m) (g : space m ⟶ space n) :
    toMatrix l n (f ≫ g) = toMatrix l m f * toMatrix m n g := by
  ext i k
  exact (congrArg OneObject.toElem (Mat_.comp_apply f g i k)).trans
    (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem toMatrix_id (n : ℕ) : toMatrix n n (𝟙 _) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    exact (congrArg OneObject.toElem (Mat_.id_apply_self (space n) i)).trans
      (Matrix.one_apply_eq i).symm
  · exact (congrArg OneObject.toElem (Mat_.id_apply_of_ne (space n) i j h)).trans
      (Matrix.one_apply_ne h).symm

theorem toMatrix_dagger {m n : ℕ} (f : space m ⟶ space n) :
    toMatrix n m (dagger f) = (toMatrix m n f).conjTranspose :=
  rfl

/-- The rows of a matrix with `n` columns form a frame of `ℂⁿ` over `ℂ` exactly when the columns are
orthonormal. -/
theorem isFrame_row_iff {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) :
    IsFrame (fun k => (toMatrix 1 n).symm (Matrix.replicateRow (Fin 1) (V k))) ↔
      V.conjTranspose * V = 1 := by
  refine (toMatrix n n).injective.eq_iff.symm.trans ?_
  rw [map_sum, toMatrix_id]
  simp_rw [toMatrix_comp, toMatrix_dagger, AddEquiv.apply_symm_apply]
  refine Eq.congr_left ?_
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply]

/-- Three vectors of the plane that form a frame. -/
theorem isFrame_three :
    IsFrame fun k => (toMatrix 1 2).symm (Matrix.replicateRow (Fin 1)
      ((!![2/3, -2/3; 2/3, 1/3; 1/3, 2/3] : Matrix (Fin 3) (Fin 2) ℂ) k)) := by
  rw [isFrame_row_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

end Matrices

section Algebra

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Over an algebra with an involution the frames are those of the algebra as a Hilbert module over
itself, with the inner product `⟨a, b⟩ = a⋆ b`. -/
theorem isFrame_ofElem_iff {ι : Type} [Fintype ι] (u : ι → A) :
    IsFrame (fun i => OneObject.ofElem ⟨⟩ ⟨⟩ (u i)) ↔
      BimoduleForm.IsFrame (BimoduleForm.unit A) fun i => Subfactor.regularBimod.equiv ℂ A (u i) :=
  (BimoduleFrameTests.isFrame_unit_iff u).symm

/-- The matrix units of the first column form a frame of the algebra of matrices. -/
theorem isFrame_single : IsFrame fun i : Fin 2 =>
    OneObject.ofElem ⟨⟩ ⟨⟩ (Matrix.single i 0 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ∑ i : Fin 2, (Matrix.single i 0 1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (Matrix.single i 0 1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]
  exact h

/-- A number that does not have the absolute value `1` is no frame. -/
theorem not_isFrame_two : ¬ IsFrame fun _ : Unit => OneObject.ofElem ⟨⟩ ⟨⟩ (2 : ℂ) := by
  intro h
  have h' : ∑ _ : Unit, (2 : ℂ) * star 2 = 1 := h
  norm_num at h'

end Algebra

end Published2.DaggerFrameTests
