import Canon.Lemmas.Links3.FusionCategory.HilbFamily
import Canon.Published3.FusionCategory.BraidedCategory.Sanity
import Canon.Published3.FusionCategory.DaggerCategory

/-!
# Tests for the adjoints in the fusion category of complex F-symbols

* The category with its adjoints is equivalent to the category of families of Hilbert spaces.
* The standard bases of the splitting spaces are orthonormal.
* The category is a unitary fusion category exactly if the F-symbols are unitary, and a braiding is
  unitary exactly if the R-symbols are.
* The Fibonacci category is unitary, and its Galois conjugate, the Yang-Lee category, is not.
-/

namespace Published3.DaggerCategorySanity

universe u

open CategoryTheory MonoidalCategory TensorCat.DaggerCategory
open scoped ComplexConjugate

variable {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem ℂ S)

/-- The category with its adjoints is equivalent to the category of families of finite-dimensional
Hilbert spaces, in which the adjoint of a morphism consists of the adjoint linear maps. -/
theorem exists_equivalence_hilbFamily :
    ∃ F : T.MatrixCat ⥤ gradedVecCategories.HilbFamily.{u, u} S, F.IsEquivalence ∧
      ∀ (X Y : T.MatrixCat) (f : X ⟶ Y), F.map (T.daggerCategory.dagger f) =
        TensorCat.DaggerCategory.dagger (F.map f) :=
  ⟨T.toHilbFamily, inferInstance, fun _ _ => FSymbolSystem.toHilbFamily_map_dagger⟩

/-- The standard bases are orthonormal: the adjoint of a basis vector of a splitting space is the
dual basis vector. -/
theorem dagger_v (a b c : S) :
    T.daggerCategory.dagger (T.standardBases.v a b c) = T.standardBases.w a b c := by
  refine FusionMat.hom_ext fun i j => ?_
  change conj (if i.2.2 = c ∧ T.N a b c then (1 : ℂ) else 0) =
    if i.2.2 = c ∧ T.N a b c then 1 else 0
  split_ifs <;> simp

/-- The category is a unitary fusion category exactly if the F-matrices are unitary. -/
theorem isUnitaryFusion_iff [hF : TensorCat.IsFusion ℂ T.MatrixCat] :
    letI := T.daggerCategory
    TensorCat.IsUnitaryFusion T.MatrixCat ↔
      ∀ a b c d e f, T.FInv a b c d f e = conj (T.F a b c d e f) := by
  let _ := T.daggerCategory
  refine ⟨fun h a b c d e f => ?_, fun h => FusionMat.isUnitaryFusion T.N T.coherent h hF⟩
  have hid : ∀ X : T.MatrixCat, dagger (𝟙 X) = 𝟙 X := fun X => by
    rw [← Category.comp_id (dagger (𝟙 X))]
    nth_rw 2 [← dagger_dagger (𝟙 X)]
    rw [← dagger_comp, Category.comp_id, dagger_dagger]
  have hv := dagger_v T
  have hw : ∀ a b c, dagger (T.standardBases.w a b c) = T.standardBases.v a b c := fun a b c => by
    rw [← dagger_v, dagger_dagger]
  have hF : T.standardBases.fSymbol = T.F := StandardBasesSanity.fSymbol_standardBases T
  have hI : T.standardBases.fSymbolInv = T.FInv :=
    congrArg FSymbolSystem.FInv (StandardBasesSanity.fSymbolSystem_standardBases T)
  rw [← hF, ← hI]
  have key : ∀ g : T.standardBases.X d ⟶ T.standardBases.X d,
      T.standardBases.coeff d (dagger g) = conj (T.standardBases.coeff d g) := fun _ => rfl
  refine Eq.trans ?_ (key _)
  have h1 : ∀ {X Y : T.MatrixCat} (f : X ⟶ Y) (Z : T.MatrixCat),
      dagger (f ▷ Z) = dagger f ▷ Z := fun f Z => by
    rw [← tensorHom_id, h.dagger_tensorHom, hid, tensorHom_id]
  have h2 : ∀ {X Y : T.MatrixCat} (Z : T.MatrixCat) (f : X ⟶ Y),
      dagger (Z ◁ f) = Z ◁ dagger f := fun Z f => by
    rw [← id_tensorHom, h.dagger_tensorHom, hid, id_tensorHom]
  simp only [dagger_comp, h1, h2, hv, hw, h.dagger_associator, Category.assoc]
  rfl

/-- A braiding of a unitary fusion category is unitary exactly if the R-symbols are phases, that is,
if the clockwise exchange has the conjugate R-symbols. -/
theorem isUnitaryBraidedFusion_iff [hF : TensorCat.IsFusion ℂ T.MatrixCat] (β : T.Braiding) :
    letI := T.daggerCategory
    letI := β.braidedCategory
    TensorCat.IsUnitaryBraidedFusion T.MatrixCat ↔
      TensorCat.IsUnitaryFusion T.MatrixCat ∧ ∀ a b c, β.RInv b a c = conj (β.R a b c) := by
  let _ := T.daggerCategory
  let _ := β.braidedCategory
  refine ⟨fun h => ⟨h.toIsUnitaryFusion, fun a b c => ?_⟩, fun h =>
    { h.1 with dagger_braiding := fun X Y => FusionMat.adjoint_braidHom β.N_comm h.2 X Y }⟩
  by_cases hN : T.N a b c
  · have h1 := BraidedCategorySanity.v_braiding_inv β b a c
    have h2 : T.standardBases.v a b c ≫ (β_ (T.standardBases.X a) (T.standardBases.X b)).hom =
      β.R a b c • T.standardBases.v b a c := BraidedCategorySanity.hasRSymbols β a b c
    have h3 := congrArg dagger h2
    rw [dagger_comp, h.dagger_braiding, map_smulₛₗ, dagger_v, dagger_v] at h3
    have h4 := congrArg (· ≫ T.standardBases.w a b c) h1
    simp only [Category.assoc, h3, Linear.comp_smul, Linear.smul_comp,
      T.standardBases.v_w a b c hN, T.standardBases.v_w b a c (β.N_comm a b c hN)] at h4
    simpa only [FSymbol.Realization.coeff_smul_id] using
      (congrArg (T.standardBases.coeff c) h4).symm
  · rw [not_not.1 (mt (β.R_support a b c) hN),
      not_not.1 (mt (β.RInv_support b a c) fun h => hN (β.N_comm b a c h)), map_zero]

/-! ### Examples -/

section Fibonacci

open FSymbol.Fibonacci FSymbolSystemSanity

/-- The Fibonacci category is a fusion category. -/
theorem isFusion_fibonacci (d : Datum ℂ) : TensorCat.IsFusion ℂ (fibonacci d).MatrixCat :=
  Fib.isFusion d

/-- The Fibonacci category with its braiding is a unitary braided fusion category. -/
theorem exists_isUnitaryBraidedFusion_fibonacci :
    ∃ β : (fibonacci complexDatum).Braiding,
      letI := (fibonacci complexDatum).daggerCategory
      letI := β.braidedCategory
      letI := isFusion_fibonacci complexDatum
      TensorCat.IsUnitaryBraidedFusion (fibonacci complexDatum).MatrixCat := by
  obtain ⟨β, hβ, -⟩ := BraidedCategorySanity.existsUnique_braiding
    (T := fibonacci complexDatum) Fib.complexBraidedCategory
  refine ⟨β, ?_⟩
  rw [hβ]
  exact Fib.isUnitaryBraidedFusion

/-- The Yang-Lee category is the Galois conjugate of the Fibonacci category, with a negative number
`a`. With these adjoints it is not a unitary fusion category. -/
theorem exists_not_isUnitaryFusion :
    ∃ d : Datum ℂ, d.a = -(1 + Real.sqrt 5) / 2 ∧
      letI := (fibonacci d).daggerCategory
      letI := isFusion_fibonacci d
      ¬ TensorCat.IsUnitaryFusion (fibonacci d).MatrixCat := by
  have h5 : (Real.sqrt 5 : ℂ) * Real.sqrt 5 = 5 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ (r * r : ℂ) = (1 + Real.sqrt 5) / 2 := by
    refine ⟨Real.sqrt ((1 + Real.sqrt 5) / 2), by positivity, ?_⟩
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  let d : Datum ℂ :=
    { a := -(1 + Real.sqrt 5) / 2
      b := Complex.I * r
      b_mul_self := by linear_combination r * r * Complex.I_mul_I - hr
      a_mul_self_add := by linear_combination h5 / 4 }
  refine ⟨d, rfl, ?_⟩
  let _ := (fibonacci d).daggerCategory
  let _ := isFusion_fibonacci d
  rw [isUnitaryFusion_iff]
  intro h
  have h1 : d.b = conj d.b := by
    have := h 1 1 1 1 0 1
    simpa [fibonacci, FSymbol.Fibonacci.fSymbolInv, FSymbol.Fibonacci.fSymbol, fusion] using this
  have h2 : r = -r := by simpa [d] using congrArg Complex.im h1
  linarith

end Fibonacci

end Published3.DaggerCategorySanity
