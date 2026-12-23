import Canon.RepresentationTheory.Smooth.ParabolicDescent.Cuspidal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Group

noncomputable section

open MeasureTheory Polynomial Matrix.GeneralLinearGroup

namespace CuspidalSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `ℤˣ` with the discrete σ-algebra. -/
instance (priority := high) instMeasurableSpaceUnitsInt : MeasurableSpace ℤˣ := ⊤

instance instMeasurableSingletonClassUnitsInt : MeasurableSingletonClass ℤˣ :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Conjugation does not change the characteristic polynomial. -/
theorem charpoly_conj {F : Type*} [Field F] (g b : GL (Fin 2) F) :
    ((g⁻¹ * b * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).charpoly =
      (b : Matrix (Fin 2) (Fin 2) F).charpoly := by
  rw [Units.val_mul, Matrix.charpoly_mul_comm, Units.val_mul, ← mul_assoc, Units.mul_inv,
    one_mul]

/-- A `2 × 2` matrix over a field is scalar, or its minimal polynomial is its characteristic
polynomial (of degree 2). -/
theorem scalar_or_minpoly_eq_charpoly {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    M ∈ (algebraMap F (Matrix (Fin 2) (Fin 2) F)).range ∨
      ((minpoly F M).natDegree = 2 ∧ minpoly F M = M.charpoly) := by
  by_cases hM : M ∈ (algebraMap F (Matrix (Fin 2) (Fin 2) F)).range
  · exact Or.inl hM
  right
  have hint : IsIntegral F M := IsIntegral.of_finite F M
  have h2 : 2 ≤ (minpoly F M).natDegree := (minpoly.two_le_natDegree_iff hint).mpr hM
  have hc : M.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hle : (minpoly F M).natDegree ≤ 2 := by
    have := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly M) (Matrix.charpoly_monic M).ne_zero
    rwa [hc] at this
  have hd : (minpoly F M).natDegree = 2 := le_antisymm hle h2
  refine ⟨hd, (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (Matrix.charpoly_monic M)
    (Matrix.minpoly_dvd_charpoly M) ?_).symm⟩
  rw [hc, hd]

/-- The scalar `a ∈ M₂(F)` has characteristic polynomial `(X - a)²`. -/
theorem charpoly_algebraMap_fin_two {F : Type*} [Field F] (a : F) :
    (algebraMap F (Matrix (Fin 2) (Fin 2) F) a).charpoly = (X - C a) ^ 2 := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.algebraMap_matrix_apply, Fin.isValue, if_true, one_ne_zero, zero_ne_one,
    if_false, mul_zero, sub_zero, Algebra.algebraMap_self, RingHom.id_apply]
  rw [show C (a + a) = 2 * C a by rw [C_add]; ring, C_mul]
  ring

/-- `(X - a)²` is not separable. -/
theorem not_separable_X_sub_C_sq {F : Type*} [Field F] (a : F) : ¬ ((X - C a) ^ 2).Separable :=
  fun h => not_isUnit_X_sub_C a (h.squarefree (X - C a) (by rw [sq]))

/-- `ℤ` is abelian: `ad x = 0`, so `charpoly (ad x) = X`. -/
theorem charpoly_ad_int (x : ℤ) : (LieAlgebra.ad ℤ ℤ x).charpoly = X := by
  have h : LieAlgebra.ad ℤ ℤ x = 0 := by
    ext
    simp [LieRing.of_associative_ring_bracket, mul_comm]
  rw [h, LinearMap.charpoly_zero, Module.finrank_self, pow_one]

/-- A `2 × 2` matrix has separable characteristic polynomial iff `τ² - 4ν ≠ 0`. -/
theorem separable_charpoly_fin_two_iff {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    M.charpoly.Separable ↔ M.trace ^ 2 - 4 * M.det ≠ 0 := by
  have key : derivative M.charpoly ^ 2 - 4 * M.charpoly = C (M.trace ^ 2 - 4 * M.det) := by
    rw [Matrix.charpoly_fin_two]
    simp only [derivative_add, derivative_X_sq, derivative_mul, derivative_C,
      derivative_X, map_sub, map_mul, map_pow, C_ofNat]
    ring
  constructor
  · intro hsep hD0
    rw [hD0, C_0, sub_eq_zero] at key
    have hu : IsUnit M.charpoly :=
      hsep.pow_right.isUnit_of_dvd' dvd_rfl ⟨4, by rw [key, mul_comm]⟩
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h0
    exact two_ne_zero h0
  · intro hD0
    refine ⟨-(4 * C (M.trace ^ 2 - 4 * M.det)⁻¹),
      C (M.trace ^ 2 - 4 * M.det)⁻¹ * derivative M.charpoly, ?_⟩
    have h : -(4 * C (M.trace ^ 2 - 4 * M.det)⁻¹) * M.charpoly +
        C (M.trace ^ 2 - 4 * M.det)⁻¹ * derivative M.charpoly * derivative M.charpoly =
        C (M.trace ^ 2 - 4 * M.det)⁻¹ * (derivative M.charpoly ^ 2 - 4 * M.charpoly) := by ring
    rw [h, key, ← C_mul, inv_mul_cancel₀ hD0, C_1]

/-- Every element of the abelian Lie algebra `ℤ` is regular. -/
theorem isRegular_int (x : ℤ) : LieAlgebra.IsRegular ℤ x := by
  obtain ⟨x₀, h₀⟩ := LieAlgebra.exists_isRegular ℤ ℤ
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank, charpoly_ad_int] at h₀ ⊢
  exact h₀

/-- The indicator of a point of `ℤ` is in `C_c^∞(ℤ)`. -/
theorem indicator_mem_smoothCompactSupport_int (a : ℤ) :
    (fun X : ℤ => if X = a then (1 : ℂ) else 0) ∈ smoothCompactSupport ℤ :=
  ⟨IsLocallyConstant.of_discrete _,
    HasCompactSupport.intro (K := {a}) isCompact_singleton fun _ hx => if_neg hx⟩

/-- Every function on the finite discrete `V` is in `C_c^∞(V)`. -/
theorem mem_smoothCompactSupport_V (φ : Fin 2 × Fin 2 → ℂ) :
    φ ∈ smoothCompactSupport (Fin 2 × Fin 2) :=
  ⟨IsLocallyConstant.of_discrete _, HasCompactSupport.of_compactSpace _⟩

/-- `diag(1, 2) ∈ GL₂(ℚ)`. -/
def diagOneTwo : GL (Fin 2) ℚ :=
  ⟨!![1, 0; 0, 2], !![1, 0; 0, 1 / 2], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The unipotent `n = (1 1; 0 1) ∈ GL₂(ℚ)`. -/
def unipotent : GL (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- `𝔪 = 𝔽₂ × 0`. -/
def mAx : AddSubgroup (Fin 2 × Fin 2) := (⊤ : AddSubgroup (Fin 2)).prod ⊥

/-- `𝔲 = 0 × 𝔽₂`. -/
def uAx : AddSubgroup (Fin 2 × Fin 2) := (⊥ : AddSubgroup (Fin 2)).prod ⊤

theorem mem_mAx (a : Fin 2) : ((a, 0) : Fin 2 × Fin 2) ∈ mAx :=
  AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_top a, AddSubgroup.zero_mem _⟩

theorem mem_uAx (a : Fin 2) : ((0, a) : Fin 2 × Fin 2) ∈ uAx :=
  AddSubgroup.mem_prod.mpr ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_top a⟩

/-- Counting measure on `𝔲 = {0, (0,1)}`. -/
def dZ : Measure uAx := Measure.dirac 0 + Measure.dirac ⟨(0, 1), mem_uAx 1⟩

theorem integral_dZ (F : uAx → ℂ) : ∫ Z, F Z ∂dZ = F 0 + F ⟨(0, 1), mem_uAx 1⟩ := by
  have h₁ : Integrable F (Measure.dirac (0 : uAx)) := Integrable.of_finite
  have h₂ : Integrable F (Measure.dirac (⟨(0, 1), mem_uAx 1⟩ : uAx)) := Integrable.of_finite
  rw [dZ, integral_add_measure h₁ h₂, integral_dirac, integral_dirac]

/-- `φ_c = 1_{(0,1)} - 1_{(0,0)}`. -/
def phiC : Fin 2 × Fin 2 → ℂ := fun X => if X = (0, 1) then 1 else if X = (0, 0) then -1 else 0

/-- `g₁₀ = 1_{(1,0)}`. -/
def g10 : Fin 2 × Fin 2 → ℂ := fun X => if X = (1, 0) then 1 else 0

/-- `φ₂ = 2 · 1_{1}` on `ℤ`. -/
def phi2 : ℤ → ℂ := fun X => if X = 1 then 2 else 0

/-- `1_{-1} ∈ C_c^∞(ℤ)`. -/
def fNeg : smoothCompactSupport ℤ := ⟨_, indicator_mem_smoothCompactSupport_int (-1)⟩

/-- Agreement: `Ĝ_F`, the regular set of `AutomorphicForm.IsRegularElement` (`minpoly` of degree 2
and separable), is the set of `g` with separable characteristic polynomial (distinct eigenvalues).
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem mem_regularSet_iff_separable {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g ∈ regularSet F ↔ (g : Matrix (Fin 2) (Fin 2) F).charpoly.Separable := by
  change AutomorphicForm.IsRegularElement F (g : Matrix (Fin 2) (Fin 2) F) ↔ _
  rcases scalar_or_minpoly_eq_charpoly (g : Matrix (Fin 2) (Fin 2) F) with ⟨a, ha⟩ | ⟨hd, he⟩
  · rw [← ha, charpoly_algebraMap_fin_two]
    refine iff_of_false (fun h => ?_) (not_separable_X_sub_C_sq a)
    have h1 := minpoly.natDegree_eq_one_iff.mpr (⟨a, rfl⟩ :
      algebraMap F (Matrix (Fin 2) (Fin 2) F) a ∈ (algebraMap F _).range)
    rw [h.1] at h1
    exact absurd h1 (by norm_num)
  · rw [AutomorphicForm.IsRegularElement, he, ← he]
    exact and_iff_right hd

/-- `diag(1, 2)` is regular.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem diagOneTwo_mem_regularSet : diagOneTwo ∈ regularSet ℚ := by
  rw [mem_regularSet_iff_separable]
  show (Matrix.charpoly !![(1 : ℚ), 0; 0, 2]).Separable
  have h : Matrix.charpoly !![(1 : ℚ), 0; 0, 2] = (X - C 1) * (X - C 2) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero, C_add, C_mul]
    ring
  rw [h]
  exact separable_X_sub_C.mul separable_X_sub_C
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by norm_num)))

/-- Non-instance: the non-scalar unipotent `(1 1; 0 1)` (eigenvalues `1, 1`) is not regular.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem unipotent_not_mem_regularSet : unipotent ∉ regularSet ℚ := by
  rw [mem_regularSet_iff_separable]
  intro h
  change (Matrix.charpoly !![(1 : ℚ), 1; 0, 1]).Separable at h
  have hc : Matrix.charpoly !![(1 : ℚ), 1; 0, 1] = (X - C 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero, mul_one, C_add, map_one]
    ring
  rw [hc] at h
  exact not_separable_X_sub_C_sq 1 h

/-- Degenerate: the identity (a scalar) is not regular.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem one_not_mem_regularSet (F : Type*) [Field F] : (1 : GL (Fin 2) F) ∉ regularSet F := by
  rw [mem_regularSet_iff_separable]
  intro h
  change (Matrix.charpoly (1 : Matrix (Fin 2) (Fin 2) F)).Separable at h
  rw [Matrix.charpoly_one, Fintype.card_fin, ← map_one C] at h
  exact not_separable_X_sub_C_sq 1 h

/-- `1 ∈ G_F = B_F` is not in `B̂_F`.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem one_not_mem_regularPart_top : (1 : GL (Fin 2) ℚ) ∉ regularPart ℚ ⊤ :=
  fun h => one_not_mem_regularSet ℚ h.2

/-- Degenerate: the trivial subgroup has no regular conjugates.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem regularConjugates_bot (F : Type*) [Field F] : regularConjugates F ⊥ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨b, ⟨hb, hr⟩, g, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot] at hb
  subst hb
  exact one_not_mem_regularSet F hr

/-- Characterisation: `B̂_F^G` is stable under `G_F`-conjugation.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem conj_mem_regularConjugates {F : Type*} [Field F] (B : Subgroup (GL (Fin 2) F))
    {x : GL (Fin 2) F} (hx : x ∈ regularConjugates F B) (h : GL (Fin 2) F) :
    h⁻¹ * x * h ∈ regularConjugates F B := by
  obtain ⟨b, hb, g, rfl⟩ := hx
  exact ⟨b, hb, g * h, by group⟩

/-- Characterisation: for `B_F = G_F`, `B̂_F^G = Ĝ_F`.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem regularConjugates_top (F : Type*) [Field F] : regularConjugates F ⊤ = regularSet F := by
  ext x
  constructor
  · rintro ⟨b, ⟨-, hb⟩, g, rfl⟩
    rw [mem_regularSet_iff_separable, charpoly_conj]
    exact (mem_regularSet_iff_separable b).mp hb
  · intro hx
    exact ⟨x, ⟨Subgroup.mem_top x, hx⟩, 1, by group⟩

/-- `diag(1, 2) ∈ B̂_F^G` for `B_F = G_F`.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
theorem diagOneTwo_mem_regularConjugates_top : diagOneTwo ∈ regularConjugates ℚ ⊤ :=
  ⟨diagOneTwo, ⟨Subgroup.mem_top _, diagOneTwo_mem_regularSet⟩, 1, by group⟩

/-- Agreement: on `GL₂(F)`, `δ(g)` (`AutomorphicForm.discriminantInvariant`, read off `minpoly`)
is `(τ(g)² - 4ν(g))/ν(g)`, for scalar `g` as well (both sides `0`).
Catalogue: nt-def-the-discriminant-invariant-g. -/
theorem discriminantInvariant_gl2 {F : Type*} [Field F] (g : GL (Fin 2) F) :
    AutomorphicForm.discriminantInvariant F (g : Matrix (Fin 2) (Fin 2) F) =
      ((g : Matrix (Fin 2) (Fin 2) F).trace ^ 2 - 4 * (g : Matrix (Fin 2) (Fin 2) F).det) /
        (g : Matrix (Fin 2) (Fin 2) F).det := by
  rcases scalar_or_minpoly_eq_charpoly (g : Matrix (Fin 2) (Fin 2) F) with ⟨a, ha⟩ | ⟨hd, he⟩
  · have h1 := minpoly.natDegree_eq_one_iff.mpr (⟨a, ha⟩ :
      (g : Matrix (Fin 2) (Fin 2) F) ∈ (algebraMap F _).range)
    rw [AutomorphicForm.discriminantInvariant, h1, if_neg (by norm_num), ← ha,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.algebraMap_matrix_apply, Fin.isValue, if_true, one_ne_zero, zero_ne_one,
      if_false, mul_zero, sub_zero, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  · rw [AutomorphicForm.discriminantInvariant, if_pos hd, he, Matrix.charpoly_fin_two]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C, discrim]
    norm_num

/-- Characterisation (JL p. 123, every characteristic): `g` is regular iff `δ(g) ≠ 0`.
Catalogue: nt-def-the-discriminant-invariant-g. -/
theorem mem_regularSet_iff_discriminantInvariant_ne_zero {F : Type*} [Field F]
    (g : GL (Fin 2) F) :
    g ∈ regularSet F ↔
      AutomorphicForm.discriminantInvariant F (g : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    (Matrix.isUnits_det_units g).ne_zero
  rw [mem_regularSet_iff_separable, separable_charpoly_fin_two_iff, discriminantInvariant_gl2,
    div_ne_zero_iff, and_iff_left hdet]

/-- Degenerate: the scalar `1` (`α₁ = α₂ = 1`) has `δ(1) = 0`.
Catalogue: nt-def-the-discriminant-invariant-g. -/
theorem discriminantInvariant_one (F : Type*) [Field F] :
    AutomorphicForm.discriminantInvariant F ((1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      0 := by
  rw [discriminantInvariant_gl2, Units.val_one, Matrix.trace_one, Matrix.det_one,
    Fintype.card_fin]
  norm_num

/-- `φ_c = 1_{(0,1)} - 1_{(0,0)}` is a (non-zero) cusp form: `φ_c^P = 0`.
Catalogue: nt-def-cuspidal-function-on-a-reductive-lie-algebra. -/
theorem isCuspForm_phiC :
    LieAlgebra.IsCuspForm (fun _ : Unit => mAx) (fun _ => uAx) (fun _ => dZ) phiC := by
  refine ⟨mem_smoothCompactSupport_V _, fun _ => funext fun Y => ?_⟩
  obtain ⟨⟨a, b⟩, hY⟩ := Y
  obtain rfl : b = 0 := AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp hY).2
  simp only [LieAlgebra.parabolicDescent, Pi.zero_apply]
  rw [integral_dZ]
  fin_cases a <;> simp [phiC]

/-- Non-instance: `g₁₀ = 1_{(1,0)}` has `g₁₀^P(0) = 0` but `g₁₀^P((1,0)) = 1`.
Catalogue: nt-def-cuspidal-function-on-a-reductive-lie-algebra. -/
theorem not_isCuspForm_g10 :
    ¬ LieAlgebra.IsCuspForm (fun _ : Unit => mAx) (fun _ => uAx) (fun _ => dZ) g10 := by
  rintro ⟨-, h⟩
  have h1 := congrFun (h ()) ⟨(1, 0), mem_mAx 1⟩
  simp only [LieAlgebra.parabolicDescent, Pi.zero_apply] at h1
  rw [integral_dZ] at h1
  simp [g10] at h1

/-- Degenerate (no proper parabolics): the constant `1` on `ℝ` is still not a cusp form, not being
compactly supported.
Catalogue: nt-def-cuspidal-function-on-a-reductive-lie-algebra. -/
theorem not_isCuspForm_one_real :
    ¬ LieAlgebra.IsCuspForm (𝔤 := ℝ) (ι := Empty) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun _ => (1 : ℂ)) := by
  rintro ⟨⟨-, hc⟩, -⟩
  have hc' : IsCompact (tsupport fun _ : ℝ => (1 : ℂ)) := hc
  rw [tsupport, Function.support_const one_ne_zero, closure_univ] at hc'
  exact noncompact_univ ℝ hc'

/-- With `ℤˣ` acting on `ℤ` and `A = ℤˣ`, `1_{0}` is a special cusp form (`0 ∈ 𝔤_e`).
Catalogue: nt-def-cusp-form. -/
theorem isSpecialCuspForm_ind0 :
    LieAlgebra.IsSpecialCuspForm ℤ ℤˣ ⊤ (fun X : ℤ => if X = 0 then (1 : ℂ) else 0) := by
  refine ⟨indicator_mem_smoothCompactSupport_int 0, ?_⟩
  rw [tsupport, closure_discrete]
  intro x hx
  obtain rfl : x = 0 := by
    by_contra h
    exact hx (if_neg h)
  refine ⟨isRegular_int 0, le_top, fun g _ => ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, Units.smul_def, smul_eq_mul, mul_zero]
  · have : Finite (MulAction.stabilizer ℤˣ (0 : ℤ) ⧸
        (⊤ : Subgroup ℤˣ).subgroupOf (MulAction.stabilizer ℤˣ (0 : ℤ))) :=
      Finite.of_surjective _ QuotientGroup.mk_surjective
    exact Finite.compactSpace

/-- Non-instance: `1_{1}` is in `C_c^∞(ℤ)` but not special: `-1 ∈ A` does not fix `1`.
Catalogue: nt-def-cusp-form. -/
theorem not_isSpecialCuspForm_ind1 :
    ¬ LieAlgebra.IsSpecialCuspForm ℤ ℤˣ ⊤ (fun X : ℤ => if X = 1 then (1 : ℂ) else 0) := by
  rintro ⟨-, h⟩
  have h1 : (1 : ℤ) ∈ LieAlgebra.ellipticLocus ℤ ℤˣ ⊤ := h (subset_tsupport _ (by simp))
  obtain ⟨-, -, hA, -⟩ := h1
  have h2 : (-1 : ℤˣ) ∈ MulAction.stabilizer ℤˣ (1 : ℤ) := hA (Subgroup.mem_top _)
  rw [MulAction.mem_stabilizer_iff, Units.smul_def] at h2
  norm_num at h2

/-- For `dg = δ_{-1}`, `dX = δ_1`, `I_{φ₂}(1_{-1}) = φ₂(1) · 1_{-1}((-1)⁻¹ · 1) = 2`.
Catalogue: nt-def-the-invariant-distribution-i-phi-attached-to-a-cusp-form-phi. -/
theorem cuspFormDistribution_phi2_fNeg :
    LieAlgebra.cuspFormDistribution (Measure.dirac (-1 : ℤˣ)) (Measure.dirac (1 : ℤ)) phi2
      (fun _ _ _ => integrable_dirac enorm_lt_top)
      (fun _ _ => integrable_dirac enorm_lt_top) fNeg = 2 := by
  show ∫ g, ∫ X, phi2 X * (fNeg : ℤ → ℂ) (g⁻¹ • X) ∂(Measure.dirac (1 : ℤ))
    ∂(Measure.dirac (-1 : ℤˣ)) = 2
  rw [integral_dirac, integral_dirac]
  simp [phi2, fNeg, Units.smul_def]

/-- Agreement: for `dg = δ_1`, `I_φ(f) = ∫ φ f dX`, the pairing of `φ` with `f`.
Catalogue: nt-def-the-invariant-distribution-i-phi-attached-to-a-cusp-form-phi. -/
theorem cuspFormDistribution_dirac_one (dX : Measure ℤ) (φ : ℤ → ℂ)
    (hin : ∀ f ∈ smoothCompactSupport ℤ, ∀ g : ℤˣ, Integrable (fun X => φ X * f (g⁻¹ • X)) dX)
    (hout : ∀ f ∈ smoothCompactSupport ℤ,
      Integrable (fun g : ℤˣ => ∫ X, φ X * f (g⁻¹ • X) ∂dX) (Measure.dirac 1))
    (f : smoothCompactSupport ℤ) :
    LieAlgebra.cuspFormDistribution (Measure.dirac 1) dX φ hin hout f =
      ∫ X, φ X * (f : ℤ → ℂ) X ∂dX := by
  show ∫ g, ∫ X, φ X * (f : ℤ → ℂ) (g⁻¹ • X) ∂dX ∂(Measure.dirac (1 : ℤˣ)) = _
  rw [integral_dirac]
  simp

end CuspidalSanity
