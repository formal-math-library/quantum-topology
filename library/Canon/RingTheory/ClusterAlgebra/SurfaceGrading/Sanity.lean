import Canon.Geometry.Hyperbolic.FigureEightGluingEquations.Sanity
import Canon.RingTheory.ClusterAlgebra.SurfaceGrading
import Canon.Topology.Knot.VolumeConjecture.FigureEightLogHolonomy
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

noncomputable section

universe u

open Matrix

namespace SurfaceGradingSanity

section Denominator

open ClusterAlgebra

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I] [Fintype I]
  (M : ExchangePattern P I)

omit [Fintype I] in
theorem cluster_root : M.cluster .root = AmbientField.var := rfl

omit [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I] [Fintype I] in
theorem aeval_var (N : MvPolynomial I (MonoidAlgebra ℤ P)) :
    MvPolynomial.aeval (AmbientField.var : I → AmbientField P I) N =
      algebraMap _ (AmbientField P I) N := by
  induction N using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply _ _ _ a
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
    rfl

omit [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I] [Fintype I] in
theorem var_ne_zero [Nontrivial (MonoidAlgebra ℤ P)] (i : I) :
    (AmbientField.var i : AmbientField P I) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)

theorem dite_choose_congr {α : Type*} {p q : α → Prop} (h : ∀ a, p a ↔ q a)
    {_ : Decidable (∃ a, p a)} {_ : Decidable (∃ a, q a)} (d : α) :
    (if hp : ∃ a, p a then hp.choose else d) = if hq : ∃ a, q a then hq.choose else d := by
  obtain rfl : p = q := funext fun a => propext (h a)
  congr

/-- With respect to the initial cluster, the cluster variable `x_i` has denominator
vector `-e_i` (`x_i = 1 / x_i^{-1}`).
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
theorem isDenominatorVector_var (i : I) :
    M.IsDenominatorVector .root (AmbientField.var i) (-Pi.single i 1) := by
  refine ⟨1, fun j hj => ?_, ?_⟩
  · rw [← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.X_dvd_monomial] at hj
    simp at hj
  · rw [cluster_root, map_one, Finset.prod_eq_single i
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

/-- Degenerate: `0` has no expansion, so its denominator vector is `0` (for `I ≠ ∅`).
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
theorem denominatorVectorAt_zero [Nonempty I] : M.denominatorVectorAt .root 0 = 0 := by
  have hne : ¬ ∃ d, M.IsDenominatorVector .root 0 d := by
    rintro ⟨d, N, hN, h⟩
    rw [cluster_root, aeval_var, eq_comm, div_eq_zero_iff] at h
    obtain ⟨i⟩ := ‹Nonempty I›
    rcases h with h | h
    · exact hN i ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h ▸ dvd_zero _)
    · exact Finset.prod_ne_zero_iff.2 (fun j _ => zpow_ne_zero _ (var_ne_zero j)) h
  unfold ExchangePattern.denominatorVectorAt
  rw [dif_neg hne]

/-- Agreement: at the initial cluster, the denominator vector is the exponent vector of the
reduced Laurent expansion `laurentDenominator` (FZ (6.1)).
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
theorem denominatorVectorAt_root (z : AmbientField P I) :
    M.denominatorVectorAt .root z = laurentDenominator z := by
  have key : ∀ d, M.IsDenominatorVector .root z d ↔ ∃ N, IsReducedLaurentExpansion z d N := by
    intro d
    simp only [ExchangePattern.IsDenominatorVector, IsReducedLaurentExpansion, cluster_root,
      aeval_var]
  unfold ExchangePattern.denominatorVectorAt laurentDenominator
  exact dite_choose_congr key 0

/-- Guard: whenever `z` has a denominator vector with respect to `x(t)`, the chosen value
`denominatorVectorAt M t z` is one.
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
theorem isDenominatorVector_denominatorVectorAt {t : RegularTree I} {z : AmbientField P I}
    (h : ∃ d, M.IsDenominatorVector t z d) :
    M.IsDenominatorVector t z (M.denominatorVectorAt t z) := by
  unfold ExchangePattern.denominatorVectorAt
  rw [dif_pos h]
  exact h.choose_spec

omit [DecidableEq I] in
theorem emultiplicity_X_prod_pow (j : I) (g : I → ℕ) :
    emultiplicity (MvPolynomial.X j : MvPolynomial I (MonoidAlgebra ℤ P))
      (∏ i, MvPolynomial.X i ^ g i) = g j := by
  classical
  have hp : Prime (MvPolynomial.X j : MvPolynomial I (MonoidAlgebra ℤ P)) :=
    MvPolynomial.X_prime
  rw [Finset.emultiplicity_prod hp, Finset.sum_eq_single j]
  · rw [emultiplicity_pow_self_of_prime hp]
  · intro i _ hij
    rw [emultiplicity_pow hp, emultiplicity_eq_zero.2
      (by rw [MvPolynomial.X_dvd_X]; exact Ne.symm hij), mul_zero]
  · simp

omit [DecidableEq I] in
theorem prod_var_zpow_ne_zero (d : I → ℤ) :
    (∏ i, AmbientField.var i ^ d i : AmbientField P I) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (var_ne_zero i)

omit [DecidableEq I] in
theorem prod_var_natCast_pow (g : I → ℕ) :
    (∏ i, AmbientField.var i ^ (g i : ℤ) : AmbientField P I) =
      algebraMap (MvPolynomial I (MonoidAlgebra ℤ P)) (AmbientField P I)
        (∏ i, MvPolynomial.X i ^ g i) := by
  simp [AmbientField.var, map_prod, map_pow, zpow_natCast]

/-- Characterisation: with respect to the initial cluster, a denominator vector is unique
(FST Def. 8.2 reads `d_{x(t)}(z)` as well defined).
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
theorem isDenominatorVector_root_unique {z : AmbientField P I} {d d' : I → ℤ}
    (h : M.IsDenominatorVector .root z d) (h' : M.IsDenominatorVector .root z d') : d = d' := by
  obtain ⟨N, hN, hf⟩ := h
  obtain ⟨N', hN', hf'⟩ := h'
  rw [cluster_root, aeval_var] at hf hf'
  obtain ⟨a, ha⟩ : ∃ a : I → ℕ, ∀ i, (a i : ℤ) = d' i + (|d i| + |d' i|) :=
    ⟨fun i => (d' i + (|d i| + |d' i|)).toNat, fun i => Int.toNat_of_nonneg
      (by linarith [abs_nonneg (d i), neg_abs_le (d' i)])⟩
  obtain ⟨b, hb⟩ : ∃ b : I → ℕ, ∀ i, (b i : ℤ) = d i + (|d i| + |d' i|) :=
    ⟨fun i => (d i + (|d i| + |d' i|)).toNat, fun i => Int.toNat_of_nonneg
      (by linarith [abs_nonneg (d' i), neg_abs_le (d i)])⟩
  have hz : ∀ i (m n : ℤ), (AmbientField.var i : AmbientField P I) ^ (m + n) =
      AmbientField.var i ^ m * AmbientField.var i ^ n := fun i m n => zpow_add₀ (var_ne_zero i) m n
  have e := hf.symm.trans hf'
  rw [div_eq_div_iff (prod_var_zpow_ne_zero d) (prod_var_zpow_ne_zero d')] at e
  have key : algebraMap _ (AmbientField P I) (N * ∏ i, MvPolynomial.X i ^ a i) =
      algebraMap _ (AmbientField P I) (N' * ∏ i, MvPolynomial.X i ^ b i) := by
    rw [map_mul, map_mul, ← prod_var_natCast_pow, ← prod_var_natCast_pow]
    simp_rw [ha, hb, hz, Finset.prod_mul_distrib]
    rw [← mul_assoc, ← mul_assoc, e]
    ring
  have key' := IsFractionRing.injective _ (AmbientField P I) key
  have hab : a = b := by
    funext j
    have := congrArg (emultiplicity (MvPolynomial.X j)) key'
    have hp : Prime (MvPolynomial.X j : MvPolynomial I (MonoidAlgebra ℤ P)) :=
      MvPolynomial.X_prime
    rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_X_prod_pow,
      emultiplicity_X_prod_pow, emultiplicity_eq_zero.2 (hN j), emultiplicity_eq_zero.2 (hN' j),
      zero_add, zero_add] at this
    exact_mod_cast this
  funext i
  have h1 := ha i
  have h2 := hb i
  rw [hab] at h1
  linarith

/-- With respect to the initial cluster, the cluster variable `x_i` has denominator
vector `d(x_i) = -e_i` (FST: `d_{x(t)}(x_i(t)) = -e_i`), not the fallback `0`.
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
theorem denominatorVectorAt_var (i : I) :
    M.denominatorVectorAt .root (AmbientField.var i) = -Pi.single i 1 :=
  isDenominatorVector_root_unique M
    (isDenominatorVector_denominatorVectorAt M ⟨_, isDenominatorVector_var M i⟩)
    (isDenominatorVector_var M i)

end Denominator


/-- Over `ℤ`, the standard form `I₂` is equivalent to `[[1, 1], [1, 2]]`
(`A = [[1, 0], [1, 1]]`, `A Aᵀ = [[1, 1], [1, 2]]`; `I₂` is not similar to it).
Catalogue: qt-def-equivalence-of-bilinear-forms-over-a-ring. -/
theorem isCongruent_one : (1 : Matrix (Fin 2) (Fin 2) ℤ).IsCongruent !![1, 1; 1, 2] := by
  refine ⟨⟨!![1, 0; 1, 1], !![1, 0; -1, 1], ?_, ?_⟩, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-instance: `[[0, 1], [-1, 0]]` and `[[0, 2], [-2, 0]]` are not equivalent over `ℤ`
(determinants `1` and `4`; a non-invertible `A = diag(2, 1)` would relate them).
Catalogue: qt-def-equivalence-of-bilinear-forms-over-a-ring. -/
theorem not_isCongruent :
    ¬ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsCongruent !![0, 2; -2, 0] := by
  rintro ⟨A, h⟩
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two_of,
    Matrix.det_fin_two_of] at hd
  rcases Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det (A : Matrix (Fin 2) (Fin 2) ℤ)).1
    A.isUnit) with h1 | h1 <;> rw [h1] at hd <;> norm_num at hd

/-- Characterisation: `Q.IsCongruent Q'` is Mathlib's equivalence of the bilinear forms
`Matrix.toBilin' Q`, `Matrix.toBilin' Q'` on `n → R` (an isometry `P` gives `Q = Pᵀ Q' P`, so
`A = (P⁻¹)ᵀ`).
Catalogue: qt-def-equivalence-of-bilinear-forms-over-a-ring. -/
theorem isCongruent_iff_equivalent {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (Q Q' : Matrix n n R) :
    Q.IsCongruent Q' ↔
      LinearMap.BilinForm.Equivalent (Matrix.toBilin' Q) (Matrix.toBilin' Q') := by
  constructor
  · rintro ⟨A, rfl⟩
    have hAB : (A : Matrix n n R) * (↑A⁻¹ : Matrix n n R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hBA : (↑A⁻¹ : Matrix n n R) * (A : Matrix n n R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    let e : (n → R) ≃ₗ[R] (n → R) := LinearEquiv.ofLinearMap (toLin' (↑A⁻¹ : Matrix n n R)ᵀ)
      (toLin' (A : Matrix n n R)ᵀ)
      (by rw [← toLin'_mul, ← transpose_mul, hAB, transpose_one, toLin'_one])
      (by rw [← toLin'_mul, ← transpose_mul, hBA, transpose_one, toLin'_one])
    refine ⟨⟨e, fun x y => ?_⟩⟩
    have hc := Matrix.toBilin'_comp ((A : Matrix n n R) * Q * (A : Matrix n n R)ᵀ)
      (↑A⁻¹ : Matrix n n R)ᵀ (↑A⁻¹ : Matrix n n R)ᵀ
    have hm : ((↑A⁻¹ : Matrix n n R)ᵀ)ᵀ * ((A : Matrix n n R) * Q * (A : Matrix n n R)ᵀ) *
        (↑A⁻¹ : Matrix n n R)ᵀ = Q := by
      rw [transpose_transpose, show (↑A⁻¹ : Matrix n n R) * ((A : Matrix n n R) * Q *
          (A : Matrix n n R)ᵀ) * (↑A⁻¹ : Matrix n n R)ᵀ = ((↑A⁻¹ : Matrix n n R) * A) * Q *
          ((A : Matrix n n R)ᵀ * (↑A⁻¹ : Matrix n n R)ᵀ) by simp only [Matrix.mul_assoc],
        ← transpose_mul, hBA, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hm] at hc
    exact LinearMap.congr_fun₂ hc x y
  · rintro ⟨e⟩
    set P := LinearMap.toMatrix' (e.toLinearEquiv : (n → R) →ₗ[R] (n → R))
    set P' := LinearMap.toMatrix' (e.toLinearEquiv.symm : (n → R) →ₗ[R] (n → R))
    have hPP' : P * P' = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hP'P : P' * P = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hQ : Pᵀ * Q' * P = Q := by
      apply Matrix.toBilin'.injective
      rw [← Matrix.toBilin'_comp, Matrix.toLin'_toMatrix']
      refine LinearMap.ext₂ fun x y => ?_
      exact e.map_app' x y
    refine ⟨⟨P'ᵀ, Pᵀ, by rw [← transpose_mul, hPP', transpose_one],
      by rw [← transpose_mul, hP'P, transpose_one]⟩, ?_⟩
    change Q' = P'ᵀ * Q * P'ᵀᵀ
    rw [transpose_transpose, ← hQ, ← mul_assoc, ← mul_assoc, ← transpose_mul, hPP',
      transpose_one, one_mul, mul_assoc, hPP', mul_one]

section FigureEight

open Complex FigureEightKnot
open scoped ComplexConjugate

/-- The points of `R` are the first shape parameters of the second tetrahedron in the triangulations
of the complement of the figure-eight knot by two positively oriented ideal tetrahedra.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem mem_parameterRegion_iff (w : ℂ) :
    w ∈ parameterRegion ↔ ∃ s : ShapedIdealTriangulation, s.shape 1 0 = w := by
  constructor
  · rintro ⟨hw, z, hz, h⟩
    obtain ⟨s, -, hs⟩ := exists_of_gluing_condition z w hz hw h
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.im_pos 1 0, s.shape 0 0, s.im_pos 0 0, s.gluing_condition⟩

/-- `σ` is an involution.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem sigma_involutive : Function.Involutive sigma := fun w => by simp [sigma]

/-- `σ` preserves the upper half-plane, where `R` lies.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem im_sigma (w : ℂ) : (sigma w).im = w.im := by simp [sigma]

/-- `σ` takes the solutions `(z, w)` of the gluing equation to solutions `(σ z, σ w)`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem gluing_sigma {z w : ℂ} (h : z * (z - 1) * (w * (w - 1)) = 1) :
    sigma z * (sigma z - 1) * (sigma w * (sigma w - 1)) = 1 := by
  have h' := congrArg conj h
  simp only [map_mul, map_sub, map_one] at h'
  rw [sigma, sigma]
  linear_combination h'

/-- `σ` is an involution of the region `R`: it maps `R` onto `R`, one to one.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem bijOn_sigma_parameterRegion : Set.BijOn sigma parameterRegion parameterRegion := by
  have hmap : Set.MapsTo sigma parameterRegion parameterRegion := by
    rintro w ⟨hw, z, hz, h⟩
    exact ⟨(im_sigma w).symm ▸ hw, sigma z, (im_sigma z).symm ▸ hz, gluing_sigma h⟩
  exact ⟨hmap, sigma_involutive.injective.injOn,
    fun w hw => ⟨sigma w, hmap hw, sigma_involutive w⟩⟩

/-- The points of the plane that `σ` leaves fixed are those of the line `Re w = 1/2`, the axis of
symmetry of `R`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem sigma_eq_self_iff (w : ℂ) : sigma w = w ↔ w.re = 1 / 2 := by
  rw [Complex.ext_iff, im_sigma]
  simp only [sigma, sub_re, one_re, conj_re, and_true]
  constructor <;> intro h <;> linarith

/-- The complete structure, at `w = e^{iπ/3}` (with `z = w`, two regular ideal tetrahedra), lies in
`R` and is left fixed by `σ`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem regular_mem_parameterRegion :
    ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) ∈ parameterRegion ∧
      sigma ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) =
        (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw : ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) *
      ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I - 1) = -1 := by
    apply Complex.ext <;> simp <;> nlinarith [h3]
  refine ⟨⟨by simp, (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I, by simp, ?_⟩,
    (sigma_eq_self_iff _).2 (by simp)⟩
  rw [hw]
  norm_num

/-- `σ` moves other points of `R`: the point `1 + i` lies in `R`, with the shape `(1 + s) / 2` of
the other tetrahedron, where `s² = -1 - 2i`, and `σ (1 + i) = i`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem sigma_one_add_I : 1 + I ∈ parameterRegion ∧ sigma (1 + I) = I := by
  refine ⟨⟨by simp, ?_⟩, by simp [sigma]⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1 - 2 * I) two_pos
  have hsim : s.im ≠ 0 := by
    intro h0
    have h := congrArg Complex.im hs
    rw [pow_two, mul_im, h0] at h
    norm_num at h
  obtain ⟨s', hs', hs'im⟩ : ∃ s' : ℂ, s' ^ 2 = -1 - 2 * I ∧ 0 < s'.im := by
    rcases lt_or_gt_of_ne hsim with h | h
    · exact ⟨-s, by rw [neg_sq, hs], by simp; linarith⟩
    · exact ⟨s, hs, h⟩
  refine ⟨(1 + s') / 2, by simp; linarith, ?_⟩
  linear_combination ((1 + I) * I / 4) * hs' + (-1 / 2 - (1 + I) / 2 : ℂ) * I_sq

/-- Non-instance: `w = 1/2 + 2i` has `Im w > 0` but is not in `R`: `z(z-1) = -4/17` has no
solution with `Im z > 0`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem not_mem_parameterRegion : ((1 / 2 : ℂ) + 2 * I) ∉ parameterRegion := by
  rintro ⟨-, z, hz, h⟩
  have hw : ((1 / 2 : ℂ) + 2 * I) * ((1 / 2 : ℂ) + 2 * I - 1) = -17 / 4 := by
    apply Complex.ext <;> norm_num
  rw [hw] at h
  have h' : z * (z - 1) = ((-4 / 17 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-4 / 17 : ℂ) * h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have h1 : z.im * (2 * z.re - 1) = 0 := by linear_combination him
  have h2 : 2 * z.re - 1 = 0 := (mul_eq_zero.1 h1).resolve_left hz.ne'
  have h3 : z.re = 1 / 2 := by linarith
  rw [h3] at hre
  nlinarith [sq_nonneg z.im]

/-- For `a` and `b` in the upper half-plane, `a (1 - b)` is no negative real number. -/
private theorem arg_mul_one_sub_ne_pi {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    (a * (1 - b)).arg ≠ Real.pi := by
  rw [Ne, arg_eq_pi_iff]
  rintro ⟨h1, h2⟩
  simp only [mul_re, mul_im, sub_re, sub_im, one_re, one_im, zero_sub] at h1 h2
  have h3 : a.im * ((1 - b.re) ^ 2 + b.im ^ 2) =
      b.im * (a.re * (1 - b.re) - a.im * -b.im) := by
    linear_combination (1 - b.re) * h2
  have h4 : 0 < a.im * ((1 - b.re) ^ 2 + b.im ^ 2) := by positivity
  rw [h3] at h4
  exact (mul_neg_of_pos_of_neg hb h1).not_gt h4

/-- The effect of `σ` on the logarithms `(u, v)` of the holonomies of the meridian and the
longitude: they become `(-ū, v̄)`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem logHolonomy_sigma {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z * w * (z - 1) * (w - 1) = 1)
    (h' : sigma z * sigma w * (sigma z - 1) * (sigma w - 1) = 1) :
    logHolonomy (sigma z) (sigma w) h' =
      (-conj (logHolonomy z w h).1, conj (logHolonomy z w h).2) := by
  have h1 : sigma w * (1 - sigma z) = conj (w * (1 - z))⁻¹ := by
    rw [eq_comm, map_inv₀]
    refine inv_eq_of_mul_eq_one_right ?_
    have e := congrArg conj h
    simp only [map_mul, map_sub, map_one] at e ⊢
    rw [sigma, sigma]
    linear_combination e
  have h2 : sigma z * (1 - sigma z) = conj (z * (1 - z)) := by
    simp only [sigma, map_mul, map_sub, map_one]
    ring
  have hu := arg_mul_one_sub_ne_pi hw hz
  have hu' : (conj (w * (1 - z))).arg ≠ Real.pi := fun e => by
    rw [arg_conj, if_neg hu] at e
    linarith [neg_pi_lt_arg (w * (1 - z))]
  have hv := arg_mul_one_sub_ne_pi hz hz
  refine Prod.ext ?_ ?_
  · change log (sigma w * (1 - sigma z)) = -conj (log (w * (1 - z)))
    rw [h1, map_inv₀, log_inv _ hu', log_conj _ hu]
  · change 2 * log (sigma z * (1 - sigma z)) = conj (2 * log (z * (1 - z)))
    rw [h2, log_conj _ hv, map_mul, map_ofNat]

/-- What `σ` does to Dehn surgery coefficients: if the structure at `w` has the coefficient
`(μ, λ)`, that is, `μ u + λ v = 2πi` for the logarithms `(u, v)` of the holonomies of the meridian
and the longitude, then the structure at `σ w` has the coefficient `(μ, -λ)`.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
theorem dehnSurgery_sigma {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z * w * (z - 1) * (w - 1) = 1)
    (h' : sigma z * sigma w * (sigma z - 1) * (sigma w - 1) = 1) {μ l : ℝ}
    (hd : μ * (logHolonomy z w h).1 + l * (logHolonomy z w h).2 = 2 * Real.pi * I) :
    μ * (logHolonomy (sigma z) (sigma w) h').1 +
      (-l : ℝ) * (logHolonomy (sigma z) (sigma w) h').2 = 2 * Real.pi * I := by
  rw [logHolonomy_sigma hz hw h h']
  have e := congrArg conj hd
  simp only [map_add, map_mul, conj_ofReal, conj_I, map_ofNat] at e
  push_cast
  linear_combination -e

end FigureEight

end SurfaceGradingSanity

