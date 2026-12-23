/-
Tests for the integral forms of Lusztig's algebra `f`.
-/
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.VermaRelations
import Canon.Lemmas.QuantumGroup.WeightGrading
import Mathlib.Data.Complex.Basic

/-!
# Tests for `LusztigAlgebraB.integralForm` and `LusztigAlgebraB.rationalForm`

* Members: `1`, the generators `θ_i`, their divided powers `θ_i^(n)` and their products lie in
  both forms, which are stable under multiplication by `q` and `q⁻¹`; each form spans `f` over
  `ℚ(q)`; the integral form lies in the rational form.
* The constant term `(1, x)` of an element of the integral form lies in `ℤ[q, q⁻¹]`, and that of
  an element of the rational form lies in `ℚ[q, q⁻¹]`.  Hence `(1/2) • 1` lies in the rational
  form and not in Lusztig's integral form, and `(1 + q)⁻¹ • 1` lies in neither: both are proper
  subrings of `f`, and they differ.
* The weight decomposition: each form is the direct sum of its parts in the weight spaces `f_ν`
  of `f`, and the weight components of a member are members.
* Each form is stable under Kashiwara's derivations `e'_i`.  Hence, for every Cartan datum, a
  multiple `c • θ_i^(n)` of a divided power lies in the integral form exactly when
  `c ∈ ℤ[q, q⁻¹]`, and in the rational form exactly when `c ∈ ℚ[q, q⁻¹]`.
* Rank one: the integral form is the `ℤ[q, q⁻¹]`-span of the divided powers `θ^(n)`, the rational
  form their `ℚ[q, q⁻¹]`-span.
* In type `A₁` the divided power `θ^(2) = θ² / (q + q⁻¹)` lies in `A_f`, while
  `θ² / (q² + q⁻²)`, the divided power taken at `q²`, does not.
* In type `B₂`, with symmetrizers `(1, 2)`, the divided powers of the short root are taken at `q`
  and those of the long root at `q²`: `θ₁² / (q + q⁻¹)` and `θ₂² / (q² + q⁻²)` lie in `A_f`, while
  `θ₂² / (q + q⁻¹)` and `θ₁² / (q² + q⁻²)` do not.
-/

namespace QuantumGroup.LusztigIntegralFormSanity

open LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-! ### The rings `ℤ[q, q⁻¹]` and `ℚ[q, q⁻¹]` -/

/-- `q` lies in `ℤ[q, q⁻¹]`. -/
theorem X_mem_laurentSubalgebra_int : (RatFunc.X : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- `q⁻¹` lies in `ℤ[q, q⁻¹]`. -/
theorem inv_X_mem_laurentSubalgebra_int : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ laurentSubalgebra ℤ ℚ :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `ℤ[q, q⁻¹]` lies in `ℚ[q, q⁻¹]`. -/
theorem laurentSubalgebra_int_le_rat {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    a ∈ laurentSubalgebra ℚ ℚ := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    have h : algebraMap ℤ (RatFunc ℚ) r = algebraMap ℚ (RatFunc ℚ) (r : ℚ) := by
      rw [eq_intCast, map_intCast]
    rw [h]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- `1/2` lies in `ℚ[q, q⁻¹]`. -/
theorem inv_two_mem_laurentSubalgebra_rat : (2 : RatFunc ℚ)⁻¹ ∈ laurentSubalgebra ℚ ℚ := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  have h : (2 : RatFunc ℚ)⁻¹ = algebraMap ℚ (RatFunc ℚ) (2⁻¹ : ℚ) := by
    rw [map_inv₀, map_ofNat]
  rw [h]
  exact Subalgebra.algebraMap_mem _ _

/-- `1/2` is not a Laurent polynomial in `q` with integer coefficients. -/
theorem inv_two_not_mem_laurentSubalgebra_int :
    (2 : RatFunc ℚ)⁻¹ ∉ laurentSubalgebra ℤ ℚ := by
  refine not_mem_adjoin_unit (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    transcendental_int_ratFunc_X (1 : (ZMod 2)ˣ) (LaurentPolynomial.C 2) 1 ?_ ?_ ?_
  · rw [laurentAEval_C]
    exact (by decide : ((2 : ℤ) : ZMod 2) = 0)
  · rw [map_one]
    exact one_ne_zero
  · rw [laurentAEval_C, map_one]
    simp

/-- `(1 + q)⁻¹` is not a Laurent polynomial in `q` with rational coefficients. -/
theorem inv_one_add_X_not_mem_laurentSubalgebra_rat :
    ((1 : RatFunc ℚ) + RatFunc.X)⁻¹ ∉ laurentSubalgebra ℚ ℚ := by
  have hne : (1 : RatFunc ℚ) + RatFunc.X ≠ 0 := by
    intro h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by linear_combination (RatFunc.X - 1) * h
    exact ratFunc_X_pow_ne_one two_ne_zero h1
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  refine not_mem_adjoin_unit (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    RatFunc.transcendental_X (-1 : ℚˣ) (1 + LaurentPolynomial.T 1) 1 ?_ ?_ ?_
  · rw [map_add, map_one, laurentAEval_T]
    simp
  · rw [map_one]
    exact one_ne_zero
  · rw [map_add, map_one, laurentAEval_T]
    simpa using mul_inv_cancel₀ hne

/-- `(q + q⁻¹) / (q² + q⁻²)` is not a Laurent polynomial in `q` with integer coefficients. -/
theorem qInt_two_div_not_mem_laurentSubalgebra_int :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ * (RatFunc.X + RatFunc.X⁻¹) ∉
      laurentSubalgebra ℤ ℚ := by
  have hne : (RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2 ≠ 0 := by
    intro h
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 8 = 1 := by
      field_simp at h
      linear_combination ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) * h
    exact ratFunc_X_pow_ne_one (by norm_num) h1
  refine not_mem_adjoin_unit (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    transcendental_int_ratFunc_X (⟨2, 9, by decide, by decide⟩ : (ZMod 17)ˣ)
    (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ?_ ?_ ?_
  · rw [map_add, laurentAEval_T, laurentAEval_T]
    decide
  · rw [map_add, laurentAEval_T, laurentAEval_T]
    decide
  · rw [map_add, laurentAEval_T, laurentAEval_T, map_add, laurentAEval_T, laurentAEval_T]
    simp only [zpow_neg, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_pow]
    rw [← mul_assoc, ← inv_pow, mul_inv_cancel₀ hne, one_mul, pow_one]

/-! ### Members of the two forms -/

/-- The divided powers `θ_i^(n)` lie in Lusztig's integral form. -/
theorem dividedPower_theta_mem (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      integralForm C :=
  Algebra.subset_adjoin ⟨i, n, rfl⟩

/-- The divided powers `θ_i^(n)` lie in the rational form. -/
theorem dividedPower_theta_mem_rationalForm (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      rationalForm C :=
  Algebra.subset_adjoin ⟨i, n, rfl⟩

/-- The generators `θ_i` lie in Lusztig's integral form. -/
theorem theta_mem (i : I) : theta C i ∈ integralForm C := by
  have h := dividedPower_theta_mem C i 1
  rwa [dividedPower_one] at h

/-- The generators `θ_i` lie in the rational form. -/
theorem theta_mem_rationalForm (i : I) : theta C i ∈ rationalForm C := by
  have h := dividedPower_theta_mem_rationalForm C i 1
  rwa [dividedPower_one] at h

/-- Products of divided powers lie in Lusztig's integral form. -/
theorem dividedPower_mul_dividedPower_mem (i j : I) (m n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) m *
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (theta C j) n ∈
      integralForm C :=
  mul_mem (dividedPower_theta_mem C i m) (dividedPower_theta_mem C j n)

/-- Lusztig's integral form is stable under multiplication by the elements of `ℤ[q, q⁻¹]`. -/
theorem smul_mem {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) {x : LusztigAlgebraB C}
    (hx : x ∈ integralForm C) : a • x ∈ integralForm C :=
  (integralForm C).smul_mem hx (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ)

/-- The rational form is stable under multiplication by the elements of `ℚ[q, q⁻¹]`. -/
theorem smul_mem_rationalForm {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℚ ℚ)
    {x : LusztigAlgebraB C} (hx : x ∈ rationalForm C) : a • x ∈ rationalForm C :=
  (rationalForm C).smul_mem hx (⟨a, ha⟩ : laurentSubalgebra ℚ ℚ)

/-- Lusztig's integral form is stable under multiplication by `q`. -/
theorem X_smul_mem {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    (RatFunc.X : RatFunc ℚ) • x ∈ integralForm C :=
  smul_mem C X_mem_laurentSubalgebra_int hx

/-- Lusztig's integral form is stable under multiplication by `q⁻¹`. -/
theorem inv_X_smul_mem {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    (RatFunc.X : RatFunc ℚ)⁻¹ • x ∈ integralForm C :=
  smul_mem C inv_X_mem_laurentSubalgebra_int hx

/-- Lusztig's integral form lies in the rational form. -/
theorem integralForm_subset_rationalForm {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    x ∈ rationalForm C := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    have h : algebraMap (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) r =
        (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h]
    exact smul_mem_rationalForm C (laurentSubalgebra_int_le_rat r.2) (one_mem _)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The classes of the words in the generators lie in Lusztig's integral form. -/
theorem mk_word_mem (w : List I) : mk C (LusztigFree.word w) ∈ integralForm C := by
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one]
    exact one_mem _
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, mk_ι]
    exact mul_mem (theta_mem C j) ih

/-- Lusztig's integral form spans `f` over `ℚ(q)`. -/
theorem span_integralForm :
    Submodule.span (RatFunc ℚ) (integralForm C : Set (LusztigAlgebraB C)) = ⊤ := by
  have key : ∀ x : LusztigAlgebraB C,
      x ∈ Submodule.span (RatFunc ℚ) (integralForm C : Set (LusztigAlgebraB C)) := by
    intro x
    induction x using induction_on with
    | h a =>
      induction a using LusztigFree.induction_word with
      | hw w => exact Submodule.subset_span (mk_word_mem C w)
      | hadd a b ha hb =>
        rw [map_add]
        exact add_mem ha hb
      | hsmul c a ha =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ha
  exact eq_top_iff.mpr fun x _ => key x

/-- The rational form spans `f` over `ℚ(q)`. -/
theorem span_rationalForm :
    Submodule.span (RatFunc ℚ) (rationalForm C : Set (LusztigAlgebraB C)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← span_integralForm C]
  exact Submodule.span_mono fun x hx => integralForm_subset_rationalForm C hx

/-! ### The weight decomposition -/

section Graded

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))

/-- The subalgebra generated by the divided powers over a ring `S` is the sum of its parts in the
weight spaces `f_ν` of `f`: products of divided powers are homogeneous. -/
theorem iSup_dividedPowerSubalgebra_inf_weightSpace :
    ⨆ ν : I →₀ ℕ, Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
        (weightSpace C ν).restrictScalars S =
      Subalgebra.toSubmodule (dividedPowerSubalgebra C S) := by
  refine le_antisymm (iSup_le fun ν => inf_le_left) fun x hx => ?_
  refine Algebra.adjoin_induction (p := fun x _ => x ∈ ⨆ ν : I →₀ ℕ,
    Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
      (weightSpace C ν).restrictScalars S) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, k, rfl⟩
    exact Submodule.mem_iSup_of_mem (Finsupp.single i k)
      ⟨Algebra.subset_adjoin ⟨i, k, rfl⟩, dividedPower_theta_mem_weightSpace C _ i k⟩
  · intro a
    refine Submodule.mem_iSup_of_mem 0 ⟨Subalgebra.algebraMap_mem _ a, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_weightSpace C)
  · intro x y _ _ hx hy
    exact add_mem hx hy
  · intro x y _ _ hx hy
    refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ ν : I →₀ ℕ,
      Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
        (weightSpace C ν).restrictScalars S) hx ?_ ?_ ?_
    · intro ν x hxν
      refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ ν : I →₀ ℕ,
        Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
          (weightSpace C ν).restrictScalars S) hy ?_ ?_ ?_
      · intro ν' y hyν'
        exact Submodule.mem_iSup_of_mem (ν + ν')
          ⟨(dividedPowerSubalgebra C S).mul_mem hxν.1 hyν'.1, mul_mem_weightSpace C hxν.2 hyν'.2⟩
      · rw [mul_zero]
        exact zero_mem _
      · intro a b ha hb
        rw [mul_add]
        exact add_mem ha hb
    · rw [zero_mul]
      exact zero_mem _
    · intro a b ha hb
      rw [add_mul]
      exact add_mem ha hb

/-- The weight spaces of `f` are independent as modules over a subring `S` of `ℚ(q)`. -/
theorem iSupIndep_restrictScalars_weightSpace :
    iSupIndep fun ν : I →₀ ℕ => (weightSpace C ν).restrictScalars S := by
  intro μ
  have h := iSupIndep_weightSpace C μ
  rw [← Submodule.disjoint_restrictScalars_iff (S := S)] at h
  simpa only [Submodule.restrictScalars_iSup] using h

/-- The parts of the subalgebra generated by the divided powers in the weight spaces of `f` are
independent: the sum of the weight parts is direct. -/
theorem iSupIndep_dividedPowerSubalgebra_inf_weightSpace :
    iSupIndep fun ν : I →₀ ℕ => Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
      (weightSpace C ν).restrictScalars S :=
  (iSupIndep_restrictScalars_weightSpace C S).mono fun _ => inf_le_right

/-- The weight components of an element of the subalgebra generated by the divided powers lie in
it: if a sum of elements `x ν ∈ f_ν` of pairwise different weights lies in the subalgebra, so
does every `x ν`. -/
theorem mem_dividedPowerSubalgebra_of_sum_mem (s : Finset (I →₀ ℕ))
    (x : (I →₀ ℕ) → LusztigAlgebraB C) (hx : ∀ ν ∈ s, x ν ∈ weightSpace C ν)
    (h : ∑ ν ∈ s, x ν ∈ dividedPowerSubalgebra C S) :
    ∀ ν ∈ s, x ν ∈ dividedPowerSubalgebra C S := by
  classical
  intro μ hμ
  have h1 : ∑ ν ∈ s, x ν ∈ ⨆ ν : I →₀ ℕ, Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
      (weightSpace C ν).restrictScalars S := by
    rw [iSup_dividedPowerSubalgebra_inf_weightSpace]
    exact h
  rw [iSup_split_single _ μ, Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  have hle : (⨆ ν, ⨆ (_ : ν ≠ μ), Subalgebra.toSubmodule (dividedPowerSubalgebra C S) ⊓
      (weightSpace C ν).restrictScalars S) ≤
      ⨆ ν, ⨆ (_ : ν ≠ μ), (weightSpace C ν).restrictScalars S :=
    iSup₂_mono fun ν _ => inf_le_right
  have hb' : b ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), (weightSpace C ν).restrictScalars S := hle hb
  have hrest : ∑ ν ∈ s.erase μ, x ν ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), (weightSpace C ν).restrictScalars S :=
    sum_mem fun ν hν => Submodule.mem_iSup_of_mem ν
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hν) (hx ν (Finset.mem_of_mem_erase hν)))
  have h2 : x μ - a = b - ∑ ν ∈ s.erase μ, x ν := by
    rw [← Finset.add_sum_erase s x hμ] at hab
    rw [sub_eq_sub_iff_add_eq_add, ← hab]
    abel
  have h3 : x μ - a = 0 :=
    Submodule.disjoint_def.mp (iSupIndep_restrictScalars_weightSpace C S μ) _
      (sub_mem (hx μ hμ) ha.2) (h2 ▸ sub_mem hb' hrest)
  rw [sub_eq_zero.mp h3]
  exact ha.1

end Graded

/-- Lusztig's integral form is graded by the weights: `A_f` is the sum of its parts
`A_f ∩ f_ν` in the weight spaces of `f`. -/
theorem iSup_integralForm_inf_weightSpace :
    ⨆ ν : I →₀ ℕ, Subalgebra.toSubmodule (integralForm C) ⊓
        (weightSpace C ν).restrictScalars (laurentSubalgebra ℤ ℚ) =
      Subalgebra.toSubmodule (integralForm C) :=
  iSup_dividedPowerSubalgebra_inf_weightSpace C _

/-- The sum `A_f = ⨁_ν (A_f ∩ f_ν)` is direct. -/
theorem iSupIndep_integralForm_inf_weightSpace :
    iSupIndep fun ν : I →₀ ℕ => Subalgebra.toSubmodule (integralForm C) ⊓
      (weightSpace C ν).restrictScalars (laurentSubalgebra ℤ ℚ) :=
  iSupIndep_dividedPowerSubalgebra_inf_weightSpace C _

/-- The weight components of an element of Lusztig's integral form lie in the integral form. -/
theorem mem_integralForm_of_sum_mem (s : Finset (I →₀ ℕ)) (x : (I →₀ ℕ) → LusztigAlgebraB C)
    (hx : ∀ ν ∈ s, x ν ∈ weightSpace C ν) (h : ∑ ν ∈ s, x ν ∈ integralForm C) :
    ∀ ν ∈ s, x ν ∈ integralForm C :=
  mem_dividedPowerSubalgebra_of_sum_mem C _ s x hx h

/-- The rational form is graded by the weights: it is the sum of its parts in the weight spaces
of `f`. -/
theorem iSup_rationalForm_inf_weightSpace :
    ⨆ ν : I →₀ ℕ, Subalgebra.toSubmodule (rationalForm C) ⊓
        (weightSpace C ν).restrictScalars (laurentSubalgebra ℚ ℚ) =
      Subalgebra.toSubmodule (rationalForm C) :=
  iSup_dividedPowerSubalgebra_inf_weightSpace C _

/-- The sum of the weight parts of the rational form is direct. -/
theorem iSupIndep_rationalForm_inf_weightSpace :
    iSupIndep fun ν : I →₀ ℕ => Subalgebra.toSubmodule (rationalForm C) ⊓
      (weightSpace C ν).restrictScalars (laurentSubalgebra ℚ ℚ) :=
  iSupIndep_dividedPowerSubalgebra_inf_weightSpace C _

/-- The weight components of an element of the rational form lie in the rational form. -/
theorem mem_rationalForm_of_sum_mem (s : Finset (I →₀ ℕ)) (x : (I →₀ ℕ) → LusztigAlgebraB C)
    (hx : ∀ ν ∈ s, x ν ∈ weightSpace C ν) (h : ∑ ν ∈ s, x ν ∈ rationalForm C) :
    ∀ ν ∈ s, x ν ∈ rationalForm C :=
  mem_dividedPowerSubalgebra_of_sum_mem C _ s x hx h

/-! ### Constant terms -/

/-- The constant term `(1, x y)` of a product is the product of the constant terms. -/
theorem form_one_mul (x y : LusztigAlgebraB C) :
    form C 1 (x * y) = form C 1 x * form C 1 y := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← map_mul, ← map_one (mk C), form_mk, form_mk, form_mk, LusztigFree.form_one,
        LusztigFree.form_one, LusztigFree.form_one, map_mul]

/-- The constant term of `θ_i` is `0`. -/
theorem form_one_theta (i : I) : form C 1 (theta C i) = 0 := by
  rw [← mk_ι, ← map_one (mk C), form_mk, LusztigFree.form_one]
  simp [FreeAlgebra.algebraMapInv]

/-- The constant term of a divided power `θ_i^(n)` is `1` for `n = 0` and `0` otherwise. -/
theorem form_one_dividedPower_theta (i : I) (n : ℕ) :
    form C 1 (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n) = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · rw [dividedPower_zero, form_one_one, if_pos rfl]
  · rw [dividedPowerB, map_smul, pow_succ, form_one_mul, form_one_theta, mul_zero, smul_zero,
      if_neg (Nat.succ_ne_zero n)]

/-- The constant term of an element of Lusztig's integral form lies in `ℤ[q, q⁻¹]`. -/
theorem form_one_mem {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    form C 1 x ∈ laurentSubalgebra ℤ ℚ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, n, rfl⟩ := hx
    rw [form_one_dividedPower_theta]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | algebraMap r =>
    have h : algebraMap (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) r =
        (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h, map_smul, form_one_one, smul_eq_mul, mul_one]
    exact r.2
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [form_one_mul]; exact mul_mem hx hy

/-- The constant term of an element of the rational form lies in `ℚ[q, q⁻¹]`. -/
theorem form_one_mem_rationalForm {x : LusztigAlgebraB C} (hx : x ∈ rationalForm C) :
    form C 1 x ∈ laurentSubalgebra ℚ ℚ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, n, rfl⟩ := hx
    rw [form_one_dividedPower_theta]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | algebraMap r =>
    have h : algebraMap (laurentSubalgebra ℚ ℚ) (LusztigAlgebraB C) r =
        (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h, map_smul, form_one_one, smul_eq_mul, mul_one]
    exact r.2
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [form_one_mul]; exact mul_mem hx hy

/-- A scalar multiple `a • 1` lies in Lusztig's integral form exactly when `a ∈ ℤ[q, q⁻¹]`. -/
theorem smul_one_mem_iff (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ integralForm C ↔ a ∈ laurentSubalgebra ℤ ℚ := by
  refine ⟨fun h => ?_, fun h => smul_mem C h (one_mem _)⟩
  have h1 := form_one_mem C h
  rwa [map_smul, form_one_one, smul_eq_mul, mul_one] at h1

/-- A scalar multiple `a • 1` lies in the rational form exactly when `a ∈ ℚ[q, q⁻¹]`. -/
theorem smul_one_mem_rationalForm_iff (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ rationalForm C ↔ a ∈ laurentSubalgebra ℚ ℚ := by
  refine ⟨fun h => ?_, fun h => smul_mem_rationalForm C h (one_mem _)⟩
  have h1 := form_one_mem_rationalForm C h
  rwa [map_smul, form_one_one, smul_eq_mul, mul_one] at h1

/-- Lusztig's integral form `A_f` does not contain `(1/2) • 1`: it is a proper subring of `f`. -/
theorem inv_two_smul_one_not_mem :
    ((2 : RatFunc ℚ)⁻¹ • (1 : LusztigAlgebraB C)) ∉ integralForm C := fun h =>
  inv_two_not_mem_laurentSubalgebra_int ((smul_one_mem_iff C _).mp h)

/-- The rational form contains `(1/2) • 1`: it is larger than Lusztig's integral form. -/
theorem inv_two_smul_one_mem_rationalForm :
    ((2 : RatFunc ℚ)⁻¹ • (1 : LusztigAlgebraB C)) ∈ rationalForm C :=
  (smul_one_mem_rationalForm_iff C _).mpr inv_two_mem_laurentSubalgebra_rat

/-- The rational form does not contain `(1 + q)⁻¹ • 1`: it is a proper subring of `f`. -/
theorem inv_one_add_X_smul_one_not_mem_rationalForm :
    (((1 : RatFunc ℚ) + RatFunc.X)⁻¹ • (1 : LusztigAlgebraB C)) ∉ rationalForm C := fun h =>
  inv_one_add_X_not_mem_laurentSubalgebra_rat ((smul_one_mem_rationalForm_iff C _).mp h)

/-! ### Stability under `e'_i` and the coefficients of the divided powers -/

section Derivation

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))

/-- The integer powers of `q` lie in every subring of `ℚ(q)` that contains `q` and `q⁻¹`. -/
theorem X_zpow_mem_of_X_mem (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (m : ℤ) : (RatFunc.X : RatFunc ℚ) ^ m ∈ S := by
  rcases m with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hX m
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hX' _

/-- `τ_i` multiplies a divided power `θ_j^(m)` by `q ^ (-m (i·j))`. -/
theorem twist_dividedPower_theta (i j : I) (m : ℕ) :
    twist C i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
      (theta C j) m) =
    ((RatFunc.X : RatFunc ℚ) ^ (-((m : ℤ) * C.pairing i j))) •
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (theta C j) m := by
  rw [twist_of_mem_weightSpace C i (dividedPower_theta_mem_weightSpace C
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) j m),
    Finsupp.sum_single_index (by simp)]

/-- The image in `f` of a scalar `r` of `S` is `r • 1`. -/
theorem algebraMap_eq_smul_one (r : S) :
    algebraMap S (LusztigAlgebraB C) r = (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- The subalgebra generated by the divided powers over a ring `S` containing `q` and `q⁻¹` is
stable under the twist `τ_i`. -/
theorem twist_mem_dividedPowerSubalgebra (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) {P : LusztigAlgebraB C}
    (hP : P ∈ dividedPowerSubalgebra C S) : twist C i P ∈ dividedPowerSubalgebra C S := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, m, rfl⟩ := hx
    rw [twist_dividedPower_theta]
    exact (dividedPowerSubalgebra C S).smul_mem (Algebra.subset_adjoin ⟨j, m, rfl⟩)
      (⟨_, X_zpow_mem_of_X_mem S hX hX' _⟩ : S)
  | algebraMap r =>
    rw [algebraMap_eq_smul_one, map_smul, map_one]
    exact (dividedPowerSubalgebra C S).smul_mem (one_mem _) r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- `e'_i (θ_i^(m+1)) = q_i^(-m) θ_i^(m)`. -/
theorem der_dividedPower_theta_succ (i : I) (m : ℕ) :
    der C i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (m + 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ (-((C.d i : ℤ) * m))) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) m := by
  have h := der_dividedPower_succ_mul C i m (der_one C i)
  rw [mul_one, mul_one] at h
  rw [h]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast,
    ← zpow_mul, mul_neg]

/-- `e'_i` kills the divided powers `θ_j^(m)` with `j ≠ i`. -/
theorem der_dividedPower_theta_of_ne {i j : I} (h : j ≠ i) (m : ℕ) :
    der C i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (theta C j) m) = 0 :=
  der_eq_zero_of_mem_weightSpace C i (dividedPower_theta_mem_weightSpace C _ j m)
    (by rw [Finsupp.single_eq_of_ne (Ne.symm h)])

/-- The subalgebra generated by the divided powers over a ring `S` containing `q` and `q⁻¹` is
stable under Kashiwara's derivation `e'_i`. -/
theorem der_mem_dividedPowerSubalgebra (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) {P : LusztigAlgebraB C}
    (hP : P ∈ dividedPowerSubalgebra C S) : der C i P ∈ dividedPowerSubalgebra C S := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, m, rfl⟩ := hx
    by_cases hj : j = i
    · subst hj
      rcases m with _ | m
      · rw [dividedPower_zero, der_one]
        exact zero_mem _
      · rw [der_dividedPower_theta_succ]
        exact (dividedPowerSubalgebra C S).smul_mem (Algebra.subset_adjoin ⟨j, m, rfl⟩)
          (⟨_, X_zpow_mem_of_X_mem S hX hX' _⟩ : S)
    · rw [der_dividedPower_theta_of_ne C hj]
      exact zero_mem _
  | algebraMap r =>
    rw [algebraMap_eq_smul_one, map_smul, der_one, smul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [der_mul]
    exact add_mem (mul_mem hx hy') (mul_mem (twist_mem_dividedPowerSubalgebra C S hX hX' i hx') hy)

/-- The subalgebra generated by the divided powers is stable under the powers of `e'_i`. -/
theorem der_pow_mem_dividedPowerSubalgebra (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) (n : ℕ) {P : LusztigAlgebraB C}
    (hP : P ∈ dividedPowerSubalgebra C S) : (der C i ^ n) P ∈ dividedPowerSubalgebra C S := by
  induction n generalizing P with
  | zero => simpa using hP
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (der_mem_dividedPowerSubalgebra C S hX hX' i hP)

/-- `(e'_i)^n (θ_i^(n))` is a power of `q` times `1`. -/
theorem exists_der_pow_dividedPower_theta (i : I) (n : ℕ) :
    ∃ m : ℤ, (der C i ^ n) (dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n) =
      ((RatFunc.X : RatFunc ℚ) ^ m) • (1 : LusztigAlgebraB C) := by
  induction n with
  | zero =>
    exact ⟨0, by rw [pow_zero, Module.End.one_apply, dividedPower_zero, zpow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨-((C.d i : ℤ) * n) + m, ?_⟩
    rw [pow_succ, Module.End.mul_apply, der_dividedPower_theta_succ, map_smul, hm, smul_smul,
      ← zpow_add₀ RatFunc.X_ne_zero]

/-- For every Cartan datum, a multiple `c • θ_i^(n)` of a divided power lies in the subalgebra
generated by the divided powers over a ring `S` containing `q` and `q⁻¹` exactly when `c ∈ S`. -/
theorem smul_dividedPower_theta_mem_dividedPowerSubalgebra_iff (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) (c : RatFunc ℚ) (n : ℕ) :
    c • dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n ∈ dividedPowerSubalgebra C S ↔ c ∈ S := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_der_pow_dividedPower_theta C i n
    have h1 := LusztigAlgebraB.form_one_mem_of_mem_integralForm C S
      (der_pow_mem_dividedPowerSubalgebra C S hX hX' i n h)
    rw [map_smul, hm, smul_smul, map_smul, form_one_one, smul_eq_mul, mul_one] at h1
    have h2 := mul_mem h1 (X_zpow_mem_of_X_mem S hX hX' (-m))
    rwa [mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one] at h2
  · intro h
    exact (dividedPowerSubalgebra C S).smul_mem (Algebra.subset_adjoin ⟨i, n, rfl⟩) (⟨c, h⟩ : S)

end Derivation

/-- For every Cartan datum, a multiple `c • θ_i^(n)` of a divided power lies in Lusztig's
integral form exactly when `c ∈ ℤ[q, q⁻¹]`. -/
theorem smul_dividedPower_theta_mem_iff (i : I) (c : RatFunc ℚ) (n : ℕ) :
    c • dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n ∈ integralForm C ↔ c ∈ laurentSubalgebra ℤ ℚ :=
  smul_dividedPower_theta_mem_dividedPowerSubalgebra_iff C _ X_mem_laurentSubalgebra_int
    inv_X_mem_laurentSubalgebra_int i c n

/-- For every Cartan datum, a multiple `c • θ_i^(n)` of a divided power lies in the rational
form exactly when `c ∈ ℚ[q, q⁻¹]`. -/
theorem smul_dividedPower_theta_mem_rationalForm_iff (i : I) (c : RatFunc ℚ) (n : ℕ) :
    c • dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n ∈ rationalForm C ↔ c ∈ laurentSubalgebra ℚ ℚ :=
  smul_dividedPower_theta_mem_dividedPowerSubalgebra_iff C _
    (laurentSubalgebra_int_le_rat X_mem_laurentSubalgebra_int)
    (laurentSubalgebra_int_le_rat inv_X_mem_laurentSubalgebra_int) i c n

/-! ### Rank one: the forms are the spans of the divided powers -/

section RankOne

variable [Unique I] {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)}

/-- The Gaussian binomial coefficients at `q^d` lie in every subring of `ℚ(q)` that contains `q`
and `q⁻¹`. -/
theorem qBinomial_mem_of_X_mem (S : Subalgebra R₀ (RatFunc ℚ)) (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (d n r : ℕ) :
    qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) n r ∈ S := by
  refine qBinomial_mem S _ ?_ ?_ n r
  · rw [Units.val_pow_eq_pow_val]
    exact pow_mem hX d
  · rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hX' d

/-- In rank one the subalgebra generated by the divided powers over a ring `S` containing `q` and
`q⁻¹` is the `S`-span of the divided powers `θ^(n)`, since
`θ^(m) θ^(n) = [m+n choose m] θ^(m+n)`. -/
theorem toSubmodule_dividedPowerSubalgebra_eq_span (S : Subalgebra R₀ (RatFunc ℚ))
    (hX : (RatFunc.X : RatFunc ℚ) ∈ S) (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) :
    Subalgebra.toSubmodule (dividedPowerSubalgebra C S) =
      Submodule.span S (Set.range fun n : ℕ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have hmul : ∀ x y : LusztigAlgebraB C,
        x ∈ Submodule.span S (Set.range fun n : ℕ =>
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
            (theta C default) n) →
        y ∈ Submodule.span S (Set.range fun n : ℕ =>
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
            (theta C default) n) →
        x * y ∈ Submodule.span S (Set.range fun n : ℕ =>
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
            (theta C default) n) := by
      intro x y hx hy
      have h := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_le.mpr ?_ h
      rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      beta_reduce
      rw [dividedPower_mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos default) (m + n))]
      exact Submodule.smul_mem _ (⟨_, qBinomial_mem_of_X_mem S hX hX' (C.d default) (m + n) m⟩ : S)
        (Submodule.subset_span ⟨m + n, rfl⟩)
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, n, rfl⟩ := hx
      rw [Subsingleton.elim i default]
      exact Submodule.subset_span ⟨n, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, dividedPower_zero _ _⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact hmul x y hx hy
  · rintro _ ⟨n, rfl⟩
    exact Algebra.subset_adjoin ⟨default, n, rfl⟩

/-- In rank one Lusztig's integral form `A_f` is the `ℤ[q, q⁻¹]`-span of the divided powers
`θ^(n)`, `n ≥ 0`. -/
theorem toSubmodule_integralForm_eq_span :
    Subalgebra.toSubmodule (integralForm C) =
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n : ℕ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n) :=
  toSubmodule_dividedPowerSubalgebra_eq_span C _ X_mem_laurentSubalgebra_int
    inv_X_mem_laurentSubalgebra_int

/-- In rank one the rational form is the `ℚ[q, q⁻¹]`-span of the divided powers `θ^(n)`,
`n ≥ 0`. -/
theorem toSubmodule_rationalForm_eq_span :
    Subalgebra.toSubmodule (rationalForm C) =
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range fun n : ℕ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n) :=
  toSubmodule_dividedPowerSubalgebra_eq_span C _
    (laurentSubalgebra_int_le_rat X_mem_laurentSubalgebra_int)
    (laurentSubalgebra_int_le_rat inv_X_mem_laurentSubalgebra_int)

end RankOne

/-! ### Closed instances in type `A₁` -/

/-- In type `A₁` the divided power `θ^(2)` lies in Lusztig's form `A_f`. -/
theorem typeA_one_dividedPower_two_mem :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
        (theta (CartanDatum.typeA 1) 0) 2 ∈ integralForm (CartanDatum.typeA 1) :=
  dividedPower_theta_mem _ 0 2

/-- In type `A₁` the divided power `θ^(2)` lies in the rational form. -/
theorem typeA_one_dividedPower_two_mem_rationalForm :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
        (theta (CartanDatum.typeA 1) 0) 2 ∈ rationalForm (CartanDatum.typeA 1) :=
  dividedPower_theta_mem_rationalForm _ 0 2

/-- In type `A₁` the divided power `θ^(2)` is `(q + q⁻¹)⁻¹ θ²`. -/
theorem typeA_one_dividedPower_two :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
        (theta (CartanDatum.typeA 1) 0) 2 =
      ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta (CartanDatum.typeA 1) 0 ^ 2 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one, dividedPowerB, qFactorial_two, Ring.inverse_eq_inv']
  simp

/-- In type `A₁` the element `θ² / (q + q⁻¹)` lies in Lusztig's form `A_f`. -/
theorem typeA_one_theta_sq_div_mem :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta (CartanDatum.typeA 1) 0 ^ 2 ∈
      integralForm (CartanDatum.typeA 1) := by
  rw [← typeA_one_dividedPower_two]
  exact typeA_one_dividedPower_two_mem

/-- In type `A₁` the element `θ² / (q + q⁻¹)` lies in the rational form. -/
theorem typeA_one_theta_sq_div_mem_rationalForm :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta (CartanDatum.typeA 1) 0 ^ 2 ∈
      rationalForm (CartanDatum.typeA 1) := by
  rw [← typeA_one_dividedPower_two]
  exact typeA_one_dividedPower_two_mem_rationalForm

/-- In type `A₁` Lusztig's form `A_f` is the `ℤ[q, q⁻¹]`-span of the divided powers `θ^(n)`. -/
theorem typeA_one_toSubmodule_integralForm_eq_span :
    Subalgebra.toSubmodule (integralForm (CartanDatum.typeA 1)) =
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n : ℕ =>
        dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n) :=
  toSubmodule_integralForm_eq_span _

/-- In type `A₁`, `(1/2) • 1` does not lie in Lusztig's form `A_f`. -/
theorem typeA_one_inv_two_smul_one_not_mem :
    ((2 : RatFunc ℚ)⁻¹ • (1 : LusztigAlgebraB (CartanDatum.typeA 1))) ∉
      integralForm (CartanDatum.typeA 1) :=
  inv_two_smul_one_not_mem _

/-- In type `A₁`, `(1/2) • 1` lies in the rational form. -/
theorem typeA_one_inv_two_smul_one_mem_rationalForm :
    ((2 : RatFunc ℚ)⁻¹ • (1 : LusztigAlgebraB (CartanDatum.typeA 1))) ∈
      rationalForm (CartanDatum.typeA 1) :=
  inv_two_smul_one_mem_rationalForm _

/-- In type `A₁`, `(1 + q)⁻¹ • 1` does not lie in the rational form. -/
theorem typeA_one_inv_one_add_X_smul_one_not_mem_rationalForm :
    (((1 : RatFunc ℚ) + RatFunc.X)⁻¹ • (1 : LusztigAlgebraB (CartanDatum.typeA 1))) ∉
      rationalForm (CartanDatum.typeA 1) :=
  inv_one_add_X_smul_one_not_mem_rationalForm _

/-- In type `A₁` the element `θ² / (q² + q⁻²)`, the second divided power taken at the parameter
`q²` instead of `q`, does not lie in Lusztig's form `A_f`. -/
theorem typeA_one_theta_sq_div_not_mem :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ • theta (CartanDatum.typeA 1) 0 ^ 2 ∉
      integralForm (CartanDatum.typeA 1) := by
  intro h
  have hq : qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
      (CartanDatum.typeA 1).d 0) 2 = RatFunc.X + RatFunc.X⁻¹ := by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [qFactorial_two, hd, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [theta_pow_eq_smul_dividedPower, hq, smul_smul] at h
  exact qInt_two_div_not_mem_laurentSubalgebra_int
    ((smul_dividedPower_theta_mem_iff (CartanDatum.typeA 1) 0 _ 2).mp h)

/-! ### Closed instances in type `B₂`: the symmetrizers enter -/

/-- `(q² + q⁻²) / (q + q⁻¹)` is not a Laurent polynomial in `q` with rational coefficients. -/
theorem qInt_two_sq_div_not_mem_laurentSubalgebra_rat :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ * (RatFunc.X ^ 2 + RatFunc.X⁻¹ ^ 2) ∉
      laurentSubalgebra ℚ ℚ := by
  have hne : (RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 4 = 1 := by
      field_simp at h
      linear_combination ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) * h
    exact ratFunc_X_pow_ne_one (by norm_num) h1
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  refine not_mem_adjoin_unit (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    RatFunc.transcendental_X (Units.mk0 Complex.I Complex.I_ne_zero)
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
    (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) ?_ ?_ ?_
  · rw [map_add, laurentAEval_T, laurentAEval_T]
    simp
  · rw [map_add, laurentAEval_T, laurentAEval_T]
    simp
  · rw [map_add, laurentAEval_T, laurentAEval_T, map_add, laurentAEval_T, laurentAEval_T]
    simp only [zpow_neg, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_pow]
    rw [pow_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- `(q² + q⁻²) / (q + q⁻¹)` is not a Laurent polynomial in `q` with integer coefficients. -/
theorem qInt_two_sq_div_not_mem_laurentSubalgebra_int :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ * (RatFunc.X ^ 2 + RatFunc.X⁻¹ ^ 2) ∉
      laurentSubalgebra ℤ ℚ := fun h =>
  qInt_two_sq_div_not_mem_laurentSubalgebra_rat (laurentSubalgebra_int_le_rat h)

/-- In type `B₂` the symmetrizers are `d = (1, 2)`: the first simple root is short, the second
long. -/
theorem typeB2_d : CartanDatum.typeB2.d 0 = 1 ∧ CartanDatum.typeB2.d 1 = 2 :=
  ⟨rfl, rfl⟩

/-- In type `B₂` the second divided power of the short root is taken at `q`:
`θ₁^(2) = θ₁² / (q + q⁻¹)`. -/
theorem typeB2_dividedPower_two_short :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ CartanDatum.typeB2.d 0)
        (theta CartanDatum.typeB2 0) 2 =
      ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 0 ^ 2 := by
  have hd : CartanDatum.typeB2.d 0 = 1 := rfl
  rw [hd, pow_one, dividedPowerB, qFactorial_two, Ring.inverse_eq_inv']
  simp

/-- In type `B₂` the second divided power of the long root is taken at `q²`:
`θ₂^(2) = θ₂² / (q² + q⁻²)`. -/
theorem typeB2_dividedPower_two_long :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ CartanDatum.typeB2.d 1)
        (theta CartanDatum.typeB2 1) 2 =
      ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 := by
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd, dividedPowerB, qFactorial_two, Ring.inverse_eq_inv']
  simp

/-- In type `B₂` the element `θ₁² / (q + q⁻¹)`, for the short root, lies in Lusztig's form
`A_f`. -/
theorem typeB2_theta_short_sq_div_mem :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 0 ^ 2 ∈
      integralForm CartanDatum.typeB2 := by
  rw [← typeB2_dividedPower_two_short]
  exact dividedPower_theta_mem _ 0 2

/-- In type `B₂` the element `θ₂² / (q² + q⁻²)`, for the long root, lies in Lusztig's form
`A_f`. -/
theorem typeB2_theta_long_sq_div_mem :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∈
      integralForm CartanDatum.typeB2 := by
  rw [← typeB2_dividedPower_two_long]
  exact dividedPower_theta_mem _ 1 2

/-- In type `B₂` the element `θ₂² / (q + q⁻¹)`, the second divided power of the long root taken
at `q` instead of `q₂ = q²`, does not lie in the rational form. -/
theorem typeB2_theta_long_sq_div_not_mem_rationalForm :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∉
      rationalForm CartanDatum.typeB2 := by
  intro h
  have hq : qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
      CartanDatum.typeB2.d 1) 2 = RatFunc.X ^ 2 + RatFunc.X⁻¹ ^ 2 := by
    have hd : CartanDatum.typeB2.d 1 = 2 := rfl
    rw [qFactorial_two, hd, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      inv_pow]
  rw [theta_pow_eq_smul_dividedPower, hq, smul_smul] at h
  exact qInt_two_sq_div_not_mem_laurentSubalgebra_rat
    ((smul_dividedPower_theta_mem_rationalForm_iff CartanDatum.typeB2 1 _ 2).mp h)

/-- In type `B₂` the element `θ₂² / (q + q⁻¹)`, the second divided power of the long root taken
at `q` instead of `q₂ = q²`, does not lie in Lusztig's form `A_f`. -/
theorem typeB2_theta_long_sq_div_not_mem :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∉
      integralForm CartanDatum.typeB2 := fun h =>
  typeB2_theta_long_sq_div_not_mem_rationalForm (integralForm_subset_rationalForm _ h)

/-- In type `B₂` the element `θ₁² / (q² + q⁻²)`, the second divided power of the short root
taken at `q²` instead of `q₁ = q`, does not lie in Lusztig's form `A_f`. -/
theorem typeB2_theta_short_sq_div_not_mem :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ • theta CartanDatum.typeB2 0 ^ 2 ∉
      integralForm CartanDatum.typeB2 := by
  intro h
  have hq : qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
      CartanDatum.typeB2.d 0) 2 = RatFunc.X + RatFunc.X⁻¹ := by
    have hd : CartanDatum.typeB2.d 0 = 1 := rfl
    rw [qFactorial_two, hd, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [theta_pow_eq_smul_dividedPower, hq, smul_smul] at h
  exact qInt_two_div_not_mem_laurentSubalgebra_int
    ((smul_dividedPower_theta_mem_iff CartanDatum.typeB2 0 _ 2).mp h)

end QuantumGroup.LusztigIntegralFormSanity
