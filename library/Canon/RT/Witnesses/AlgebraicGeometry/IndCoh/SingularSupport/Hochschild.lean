import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory MvPolynomial

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild

/-- The grading of `ℚ[y] = MvPolynomial Unit ℚ` by degree, as additive subgroups. -/
noncomputable abbrev polyGrading (i : ℕ) : AddSubgroup (MvPolynomial Unit ℚ) :=
  (homogeneousSubmodule Unit ℚ i).toAddSubgroup

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `ℚ[y]` is a graded ring for the degree grading. -/
noncomputable instance polyGrading.gradedRing : GradedRing polyGrading where
  one_mem := SetLike.GradedOne.one_mem (A := homogeneousSubmodule Unit ℚ)
  mul_mem := fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := homogeneousSubmodule Unit ℚ) ha hb
  decompose' := DirectSum.decompose (homogeneousSubmodule Unit ℚ)
  left_inv := DirectSum.Decomposition.left_inv (ℳ := homogeneousSubmodule Unit ℚ)
  right_inv := DirectSum.Decomposition.right_inv (ℳ := homogeneousSubmodule Unit ℚ)

/-- A homogeneous polynomial of degree `i` in one variable is `c • y ^ i`. -/
theorem eq_monomial_of_isHomogeneous {a : MvPolynomial Unit ℚ} {i : ℕ} (ha : a.IsHomogeneous i) :
    a = monomial (Finsupp.single () i) (coeff (Finsupp.single () i) a) := by
  ext d
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
  · refine ha.coeff_eq_zero fun hd => h ?_
    rw [Finsupp.unique_single d, Finsupp.degree_single] at hd
    rw [Finsupp.unique_single d, ← hd]

/-- The coefficient of `y ^ (i + j)` in a product of homogeneous polynomials. -/
theorem coeff_mul_of_isHomogeneous {a b : MvPolynomial Unit ℚ} {i j : ℕ} (ha : a.IsHomogeneous i)
    (hb : b.IsHomogeneous j) :
    coeff (Finsupp.single () (i + j)) (a * b) =
      coeff (Finsupp.single () i) a * coeff (Finsupp.single () j) b := by
  conv_lhs => rw [eq_monomial_of_isHomogeneous ha, eq_monomial_of_isHomogeneous hb]
  rw [monomial_mul, ← Finsupp.single_add, coeff_monomial, if_pos rfl]

/-- The complex `P`: `Pⁿ = ℚ` for every `n`, zero differential. -/
noncomputable def periodicComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d _ _ := 0

/-- `q` times the identity maps `P → P[m]`. -/
noncomputable def scalarShift (m : ℤ) (q : ℚ) : periodicComplex ⟶ periodicComplex⟦m⟧ where
  f _ := q • 𝟙 (ModuleCat.of ℚ ℚ)
  comm' _ _ _ := by simp [periodicComplex]

@[simp]
theorem scalarShift_f (m : ℤ) (q : ℚ) (n : ℤ) :
    (scalarShift m q).f n = q • 𝟙 (ModuleCat.of ℚ ℚ) := rfl

theorem scalarShift_zero (m : ℤ) : scalarShift m 0 = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => by simp; rfl

theorem scalarShift_add (m : ℤ) (q q' : ℚ) :
    scalarShift m (q + q') = scalarShift m q + scalarShift m q' :=
  HomologicalComplex.hom_ext _ _ fun _ => by simp [add_smul]; rfl

/-- The unit isomorphism `P[0] ≅ P` is the identity in each degree. -/
theorem shiftFunctorZero'_inv_app_f (m : ℤ) (h : m = 0) (n : ℤ) :
    ((shiftFunctorZero' (CochainComplex (ModuleCat.{0} ℚ) ℤ) m h).inv.app periodicComplex).f n =
      𝟙 (ModuleCat.of ℚ ℚ) := by
  subst h
  simp only [shiftFunctorZero', Iso.trans_inv, eqToIso_refl, Iso.refl_inv, Category.comp_id,
    CochainComplex.shiftFunctorZero_inv_app_f]
  rfl

/-- The additivity isomorphism `P[a][b] ≅ P[a + b]` is the identity in each degree. -/
theorem shiftFunctorAdd'_inv_app_f (a b c : ℤ) (h : a + b = c) (n : ℤ) :
    ((shiftFunctorAdd' (CochainComplex (ModuleCat.{0} ℚ) ℤ) a b c h).inv.app periodicComplex).f n =
      𝟙 (ModuleCat.of ℚ ℚ) := by
  rw [CochainComplex.shiftFunctorAdd'_inv_app_f']
  rfl

/-- Composing scalar maps of `ℚ` multiplies the scalars. -/
theorem smul_id_comp (q q' : ℚ) :
    (q • 𝟙 (ModuleCat.of ℚ ℚ)) ≫ (q' • 𝟙 (ModuleCat.of ℚ ℚ)) ≫ 𝟙 (ModuleCat.of ℚ ℚ) =
      (q' * q) • 𝟙 (ModuleCat.of ℚ ℚ) := by
  rw [Category.comp_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]

/-- `a ∈ 𝒜 i ↦ (coefficient of y ^ i in a) • id : P → P[2i]`. -/
noncomputable def evenExtToHom (i : ℕ) :
    polyGrading i →+ ShiftedHom periodicComplex periodicComplex (2 * (i : ℤ)) where
  toFun a := scalarShift _ (coeff (Finsupp.single () i) a.1)
  map_zero' := by simp [scalarShift_zero]
  map_add' a b := by simp [scalarShift_add]

/-- Model of `EvenExtAction`: `ℚ[y]` (`y` in degree `2`) acting on `P` (`Pⁿ = ℚ`, `d = 0`), `y ^ i`
acting by the identity maps `P → P[2i]`; `End^*(P) = ℚ[z, z⁻¹]`, `y = z²`. -/
noncomputable def periodicEvenExtAction : EvenExtAction polyGrading periodicComplex where
  toHom := evenExtToHom
  map_one := HomologicalComplex.hom_ext _ _ fun n => by
    simp only [evenExtToHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, scalarShift_f, ShiftedHom.mk₀,
      HomologicalComplex.comp_f, HomologicalComplex.id_f, shiftFunctorZero'_inv_app_f]
    rw [Finsupp.single_zero, coeff_zero_one, one_smul]
    exact (Category.comp_id (𝟙 (ModuleCat.of ℚ ℚ))).symm
  map_mul i j a b := HomologicalComplex.hom_ext _ _ fun n => by
    simp only [evenExtToHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, scalarShift_f, ShiftedHom.comp,
      HomologicalComplex.comp_f, shiftFunctorAdd'_inv_app_f, CochainComplex.shiftFunctor_map_f']
    rw [coeff_mul_of_isHomogeneous a.2 b.2]
    exact (smul_id_comp _ _).symm

/-- Non-degeneracy: `y` acts by a nonzero map `P → P[2]`. -/
theorem periodicEvenExtAction_toHom_X_ne_zero :
    periodicEvenExtAction.toHom 1 ⟨X (), isHomogeneous_X ℚ ()⟩ ≠ 0 := by
  intro h
  have h₀ := congrArg (fun φ : ShiftedHom periodicComplex periodicComplex (2 * ((1 : ℕ) : ℤ)) =>
    (φ.f 0).hom (1 : ℚ)) h
  simp [periodicEvenExtAction, evenExtToHom, coeff_X] at h₀
  exact one_ne_zero (α := ℚ) h₀

end RT.Witnesses.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild
