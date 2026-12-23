/-
Tests of the dagger of formal direct sums.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Dagger
import Canon.Lemmas.TensorCat.CStarModels
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Published3.TensorCat.MatDagger
import Canon.TensorCat.UnitaryModule
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests of the dagger of formal direct sums

For complex matrices it is the conjugate transpose.  It restricts to the dagger of the category
itself, the adjoint of the inclusion of a summand is the projection to it, and no other dagger has
these two properties.  It is compatible with tensor products if the dagger of the category is.  The
law that `f† ∘ f` vanishes for `f = 0` only need not be inherited.
-/

namespace Published3.MatDaggerSanity

open CategoryTheory TensorCat DaggerCategory

attribute [local instance] matCompletionLinear matDagger

/-- For complex numbers as morphisms this is the conjugate transpose of complex matrices. -/
theorem toElem_dagger {M N : Mat_ (OneObject ℂ)} (F : M ⟶ N) :
    (Matrix.of fun j i => OneObject.toElem ((dagger F : N ⟶ M) j i)) =
      (Matrix.of fun i j => OneObject.toElem (F i j)).conjTranspose :=
  rfl

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- It is the dagger of `CategoryTheory.Mat_.daggerCategory`. -/
theorem matDagger_eq : matDagger C = Mat_.daggerCategory :=
  rfl

/-- The category itself has the dagger that it had. -/
theorem dagger_embedding {X Y : C} (f : X ⟶ Y) :
    dagger ((Mat_.embedding C).map f) = (Mat_.embedding C).map (dagger f) :=
  rfl

section Summands

open Classical in
/-- The inclusion of a summand. -/
noncomputable def incl (M : Mat_ C) (i : M.ι) : (Mat_.embedding C).obj (M.X i) ⟶ M :=
  fun _ j => if h : i = j then eqToHom (congrArg M.X h) else 0

open Classical in
/-- The projection to a summand. -/
noncomputable def proj (M : Mat_ C) (i : M.ι) : M ⟶ (Mat_.embedding C).obj (M.X i) :=
  fun j _ => if h : j = i then eqToHom (congrArg M.X h) else 0

/-- The adjoint of the inclusion of a summand is the projection to it. -/
theorem dagger_incl (M : Mat_ C) (i : M.ι) : dagger (incl M i) = proj M i := by
  refine Mat_.hom_ext _ _ fun j _ => ?_
  by_cases h : i = j
  · subst h
    exact ((congrArg dagger (dif_pos rfl)).trans (dagger_id _)).trans (dif_pos rfl).symm
  · exact ((congrArg dagger (dif_neg h)).trans (map_zero dagger)).trans
      (dif_neg (Ne.symm h)).symm

omit [Linear ℂ C] [DaggerCategory C] in
/-- The entries of a matrix, from the inclusions and the projections. -/
theorem incl_comp_comp_proj {M N : Mat_ C} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    incl M i ≫ f ≫ proj N j = (Mat_.embedding C).map (f i j) := by
  refine Mat_.hom_ext _ _ fun _ _ => ?_
  rw [Mat_.comp_apply, Finset.sum_eq_single i]
  · rw [Mat_.comp_apply, Finset.sum_eq_single j]
    · rw [incl, proj, dif_pos rfl, dif_pos rfl]
      exact (Category.id_comp _).trans (Category.comp_id _)
    · intro k _ hk
      rw [proj, dif_neg hk]
      exact Limits.comp_zero
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro k _ hk
    rw [incl, dif_neg (Ne.symm hk)]
    exact Limits.zero_comp
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- No other dagger extends that of the category and has the projections as the adjoints of the
inclusions. -/
theorem eq_matDagger (d : DaggerCategory (Mat_ C))
    (h₁ : @IsDaggerFunctor _ _ _ _ _ _ _ _ _ d (Mat_.embedding C))
    (h₂ : ∀ (M : Mat_ C) i, d.dagger (incl M i) = proj M i) : d = matDagger C := by
  have key : ∀ (M N : Mat_ C) (f : M ⟶ N), d.dagger f = (matDagger C).dagger f := by
    refine fun M N f => Mat_.hom_ext _ _ fun j i => (Mat_.embedding C).map_injective ?_
    rw [← incl_comp_comp_proj, ← h₂ M i, show incl N j = d.dagger (proj N j) by
      rw [← h₂, d.dagger_dagger], ← d.dagger_comp, ← d.dagger_comp, Category.assoc,
      incl_comp_comp_proj]
    exact (h₁ (f i j)).symm
  obtain ⟨f, h₁, h₂⟩ := d
  have key' : @f = @(matDagger C).dagger := by
    funext M N
    exact LinearMap.ext (key M N)
  subst key'
  rfl

end Summands

/-- The dagger is proper on the formal direct sums if sums of `f† ∘ f` are zero for `f = 0` only. -/
theorem forall_eq_zero_iff :
    (∀ (M N : Mat_ C) (F : M ⟶ N), F ≫ dagger F = 0 → F = 0) ↔
      ∀ (X : C) (ι : Type) [Fintype ι] (Y : ι → C) (f : ∀ i, X ⟶ Y i),
        ∑ i, f i ≫ dagger (f i) = 0 → ∀ i, f i = 0 := by
  constructor
  · intro h X ι _ Y f hf i
    have := h ⟨Unit, fun _ => X⟩ ⟨ι, Y⟩ (fun _ j => f j) (Mat_.hom_ext _ _ fun _ _ => hf)
    exact congrFun (congrFun this ()) i
  · intro h M N F hF
    refine Mat_.hom_ext _ _ fun i => h (M.X i) N.ι N.X (F i) ?_
    exact congrFun (congrFun hF i) i

/-- It need not be proper: for the signed conjugation of two lines it is not. -/
theorem exists_comp_dagger_eq_zero :
    ∃ (M N : Mat_ SignedLine) (F : M ⟶ N), F ≫ dagger F = 0 ∧ F ≠ 0 := by
  by_contra! h
  have h1 := forall_eq_zero_iff.1 h ⟨false⟩ Bool (fun b => ⟨b⟩)
    (fun b => SignedLine.ofComplex _ _ 1) ?_ true
  · exact one_ne_zero (congrArg SignedLine.toComplex h1)
  · rw [Fintype.sum_bool]
    refine (congrArg₂ (· + ·) (SignedLine.comp_dagger_self _)
      (SignedLine.comp_dagger_self _)).trans ?_
    have h1 (b : Bool) : SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨b⟩ 1) = 1 := rfl
    simp [SignedLine.sign, h1]

section Monoidal

open MonoidalCategory

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon Mat_.instMonoidalCategory_canon

/-- If the dagger respects the tensor product and the structure isomorphisms are unitary, the same
holds for the formal direct sums. -/
theorem dagger_tensorHom_and_unitary [MonoidalCategory C] [BraidedCategory C]
    [MonoidalPreadditive C] (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    (hα : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
    (hl : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv) (hr : ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv)
    (hβ : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv) (K L M N : Mat_ C) (F : K ⟶ L)
    (G : M ⟶ N) : dagger (F ⊗ₘ G) = dagger F ⊗ₘ dagger G ∧
      dagger (α_ K L M).hom = (α_ K L M).inv ∧ dagger (λ_ K).hom = (λ_ K).inv ∧
        dagger (ρ_ K).hom = (ρ_ K).inv ∧ dagger (β_ K L).hom = (β_ K L).inv :=
  ⟨Mat_.dagger_tensorHom h F G, Mat_.dagger_associator_hom hα K L M,
    Mat_.dagger_leftUnitor_hom hl K, Mat_.dagger_rightUnitor_hom hr K,
    Mat_.dagger_braiding_hom hβ K L⟩

end Monoidal

end Published3.MatDaggerSanity
