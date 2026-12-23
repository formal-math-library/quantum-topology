/-
Tests for the highest weight representation over the ring of Laurent series.
-/
import Canon.QuantumGroup.IntegrableCompletion
import Canon.Lemmas.QuantumGroup.IntegrableCompletion
import Canon.Lemmas.QuantumGroup.IntegrableFormLusztig
import Canon.Lemmas.QuantumGroup.IntegrableModule
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.IntegrableFormString
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Crystal.Global.IntegralFormFree
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.WeightLatticeSl2
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Tests for `IntegrableModule.Completion`, its action and its generator

Throughout, `W` is a weight lattice, `λ` a dominant weight, `V_λ^ℤ` Lusztig's form of `V(λ)`
over `A = ℤ[q, q⁻¹]`, `V_λ = ℤ((q)) ⊗_A V_λ^ℤ` and `v_λ` its generator; `U_q^ℤ` is Lusztig's form
of the quantum group, generated over `A` by the divided powers `E_i^(s)` and `F_i^(s)`.

* The ring homomorphism `A → ℤ((q))` sends `q` to the series `q` and is injective: a Laurent
  polynomial goes to itself, read as a Laurent series.  So `1 ⊗ q v_λ = q v_λ` in `V_λ`, while
  `q v_λ ≠ q⁻¹ v_λ`.
* `V_λ` is free over `ℤ((q))`: the vectors `1 ⊗ b v_λ`, for the members `b` of the canonical
  basis with `b v_λ ≠ 0`, form a basis of it, whose member at `b = 1` is the generator; and
  `V_λ^ℤ` lies in it by `x ↦ 1 ⊗ x`.
* The generator is not zero, and its coefficient is `1`: there is a linear functional on `V_λ`
  with value `s` at `s ⊗ v_λ`, and it takes the value `1` at the generator.
* The generator is not divisible by `2` in `V_λ`: the coefficients are integers.  It is
  divisible by `q + 1` in `V_λ`, while `v_λ` is not divisible by `q + 1` in `V_λ^ℤ`: the
  coefficients are Laurent series and not Laurent polynomials.
* `U_q^ℤ` lies in Lusztig's form with the torus, contains the `E_i^(s)` and the `F_i^(s)`, and
  acts on `V_λ^ℤ = U_q^ℤ v_λ` and on `V_λ`; `v_λ` is a highest weight vector of weight `λ` that
  generates: `E_i^(s) v_λ = 0` for `s ≥ 1`, `E_i F_i v_λ = [⟨h_i, λ⟩]_{q_i} v_λ`,
  `F_i^(s) v_λ = 0` exactly when `s > ⟨h_i, λ⟩`, and the vectors `u v_λ`, `u ∈ U_q^ℤ`, span `V_λ`
  over `ℤ((q))`.
* When `⟨h_i, λ⟩ = 0` for all `i`, the module `V_λ` is the line `ℤ((q)) v_λ`.
* For `𝔰𝔩₂` and the weight `m`, the module `V_m` is free of rank `m + 1`, with the basis
  `F^(k) v_λ`, `0 ≤ k ≤ m`; for the weight `1`, `U_q^ℤ` takes `F v_λ` back to `v_λ`, as the
  divided powers of `F` alone cannot.
-/

namespace QuantumGroup

namespace IntegrableCompletionSanity

open TensorProduct IntegrableModule

/-! ### The ring of Laurent series over the Laurent polynomials -/

/-- The homomorphism `ℤ[q, q⁻¹] → ℤ((q))` sends `q` to the series `q`. -/
theorem algebraMap_X :
    algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ)
        ⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ = HahnSeries.single 1 1 :=
  congrArg Units.val (RestrictedUq.map_parameterUnit (LaurentSeries ℤ) laurentSeriesUnit)

/-- The powers of the unit `q` of `ℤ((q))` are the series `q ^ n`, for every integer `n`. -/
theorem laurentSeriesUnit_zpow (n : ℤ) :
    ((laurentSeriesUnit ^ n : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = HahnSeries.single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change HahnSeries.single (n : ℤ) 1 * HahnSeries.single 1 1 = _
    rw [HahnSeries.single_mul_single, mul_one]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change HahnSeries.single (-(n : ℤ)) 1 * HahnSeries.single (-1) 1 = _
    rw [HahnSeries.single_mul_single, mul_one]
    rfl

/-- The value at the series `q` of a Laurent polynomial `f` is `f`, read as a Laurent series:
its coefficients are those of `f`. -/
theorem coeff_laurentAEval (inst : Algebra ℤ (LaurentSeries ℤ)) (f : LaurentPolynomial ℤ)
    (n : ℤ) :
    (@laurentAEval ℤ (LaurentSeries ℤ) _ _ inst laurentSeriesUnit f).coeff n = f.coeff n := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    rfl
  | C_mul_T m a =>
    have hc : (LaurentPolynomial.C a * LaurentPolynomial.T m : LaurentPolynomial ℤ).coeff n =
        if n = m then a else 0 := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      simp [eq_comm]
    rw [map_mul, laurentAEval_C, laurentAEval_T, laurentSeriesUnit_zpow, eq_intCast,
      coeff_intCast_mul_single, hc]

/-- The homomorphism `ℤ[q, q⁻¹] → ℤ((q))` is injective: a Laurent polynomial goes to itself,
read as a Laurent series. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hmem : (a : RatFunc ℚ) ∈ (laurentAEval (R₀ := ℤ) (genericParameter ℚ)).range := by
    rw [range_laurentAEval]
    exact a.2
  obtain ⟨f, hf⟩ := hmem
  have h1 := RestrictedUq.specializationHom_eq (LaurentSeries ℤ) laurentSeriesUnit a f hf
  have hf0 : f = 0 := by
    ext n
    have h := coeff_laurentAEval (Ring.toIntAlgebra _) f n
    rw [← h1, show RestrictedUq.specializationHom (LaurentSeries ℤ) laurentSeriesUnit a = 0
      from ha] at h
    simpa using h.symm
  apply Subtype.ext
  rw [← hf, hf0, map_zero]
  rfl

/-- The homomorphism `ℤ[q, q⁻¹] → ℤ((q))` sends `q ^ e` to the series `q ^ e`, for every
integer `e`. -/
theorem algebraMap_X_zpow (e : ℤ) :
    algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ)
        ⟨(RatFunc.X : RatFunc ℚ) ^ e, RootForm.X_zpow_mem_laurentSubalgebra e⟩ =
      HahnSeries.single e 1 := by
  have h1 : (⟨(RatFunc.X : RatFunc ℚ) ^ e, RootForm.X_zpow_mem_laurentSubalgebra e⟩ :
      laurentSubalgebra ℤ ℚ) =
      ((RestrictedUq.parameterUnit ^ e : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) := by
    apply Subtype.ext
    rw [RestrictedUq.parameterUnit, coe_unitOfMem_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have h2 : Units.map ((algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ) :
      laurentSubalgebra ℤ ℚ →+* LaurentSeries ℤ) : laurentSubalgebra ℤ ℚ →* LaurentSeries ℤ)
      RestrictedUq.parameterUnit = laurentSeriesUnit :=
    RestrictedUq.map_parameterUnit (LaurentSeries ℤ) laurentSeriesUnit
  rw [h1, map_val_zpow, h2, laurentSeriesUnit_zpow]

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The element `v_λ` of `V_λ^ℤ` is the highest weight vector of `V(λ)`. -/
theorem coe_integralVector :
    (integralVector W lam hlam : IntegrableModule W lam hlam) = vector W lam hlam :=
  rfl

/-! ### Freeness and the coefficient of the generator -/

/-- `V_λ` has a basis over `ℤ((q))` formed by the vectors `1 ⊗ b v_λ`, for the members `b` of
the canonical basis of the negative part with `b v_λ ≠ 0`; its member at `b = 1` is the
generator `v_λ`. -/
theorem exists_basis_completion :
    ∃ B : Module.Basis {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector W lam hlam ≠ 0}
      (LaurentSeries ℤ) (Completion.asModule W lam hlam),
      (∀ b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector W lam hlam ≠ 0},
        ∃ h : (b : LusztigAlgebraB C) • vector W lam hlam ∈ integralForm W lam hlam,
          B b = 1 ⊗ₜ ⟨(b : LusztigAlgebraB C) • vector W lam hlam, h⟩) ∧
      ∃ h1 : (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.canonicalBasis C ∧
          (1 : LusztigAlgebraB C) • vector W lam hlam ≠ 0,
        B ⟨1, h1⟩ = Completion.generator W lam hlam := by
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector W lam hlam ≠ 0}
      (laurentSubalgebra ℤ ℚ) (integralForm W lam hlam),
      ∀ b, (B b : IntegrableModule W lam hlam) = (b : LusztigAlgebraB C) • vector W lam hlam :=
    RootForm.exists_basis_integralForm C (labels W lam)
  have h1 : (1 : LusztigAlgebraB C) • vector W lam hlam ≠ 0 := by
    rw [one_smul]
    exact vector_ne_zero C (labels W lam)
  refine ⟨Algebra.TensorProduct.basis (LaurentSeries ℤ) B, fun b => ⟨?_, ?_⟩,
    ⟨LusztigAlgebraB.one_mem_canonicalBasis C, h1⟩, ?_⟩
  · rw [← hB b]
    exact (B b).2
  · rw [Algebra.TensorProduct.basis_apply]
    congr 1
    exact Subtype.ext (hB b)
  · rw [Algebra.TensorProduct.basis_apply]
    unfold Completion.generator
    congr 1
    exact Subtype.ext ((hB _).trans (one_smul _ _))

/-- Lusztig's form `V_λ^ℤ` lies in `V_λ`: the map `x ↦ 1 ⊗ x` is injective. -/
theorem one_tmul_injective :
    Function.Injective (fun x : integralForm W lam hlam =>
      ((1 : LaurentSeries ℤ) ⊗ₜ x : Completion.asModule W lam hlam)) := by
  obtain ⟨B, -⟩ : ∃ B : Module.Basis {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector W lam hlam ≠ 0}
      (laurentSubalgebra ℤ ℚ) (integralForm W lam hlam),
      ∀ b, (B b : IntegrableModule W lam hlam) = (b : LusztigAlgebraB C) • vector W lam hlam :=
    RootForm.exists_basis_integralForm C (labels W lam)
  intro x y hxy
  have h := congrArg (Algebra.TensorProduct.basis (LaurentSeries ℤ) B).repr hxy
  rw [Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.basis_repr_tmul, one_smul,
    one_smul] at h
  exact B.repr.injective (Finsupp.mapRange_injective _ (map_zero _) algebraMap_injective h)

/-- `V_λ` is a free module over `ℤ((q))`. -/
theorem free_completion : Module.Free (LaurentSeries ℤ) (Completion.asModule W lam hlam) := by
  obtain ⟨B, -⟩ := exists_basis_completion W lam hlam
  exact Module.Free.of_basis B

/-- The coefficient of `v_λ`: there is a linear functional on `V_λ` whose value at `s ⊗ v_λ` is
`s`, and its value at the generator is `1`. -/
theorem coord_generator :
    ∃ f : Completion.asModule W lam hlam →ₗ[LaurentSeries ℤ] LaurentSeries ℤ,
      (∀ s : LaurentSeries ℤ, f (s ⊗ₜ integralVector W lam hlam) = s) ∧
        f (Completion.generator W lam hlam) = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector W lam hlam ≠ 0}
      (laurentSubalgebra ℤ ℚ) (integralForm W lam hlam),
      ∀ b, (B b : IntegrableModule W lam hlam) = (b : LusztigAlgebraB C) • vector W lam hlam :=
    RootForm.exists_basis_integralForm C (labels W lam)
  have h1 : (1 : LusztigAlgebraB C) • vector W lam hlam ≠ 0 := by
    rw [one_smul]
    exact vector_ne_zero C (labels W lam)
  have hv : integralVector W lam hlam = B ⟨1, LusztigAlgebraB.one_mem_canonicalBasis C, h1⟩ :=
    Subtype.ext ((hB _).trans (one_smul _ _)).symm
  have key : ∀ s : LaurentSeries ℤ,
      (Algebra.TensorProduct.basis (LaurentSeries ℤ) B).coord
        ⟨1, LusztigAlgebraB.one_mem_canonicalBasis C, h1⟩
        (s ⊗ₜ integralVector W lam hlam) = s := by
    intro s
    rw [Module.Basis.coord_apply, hv, Algebra.TensorProduct.basis_repr_tmul,
      Module.Basis.repr_self]
    simp
  exact ⟨_, key, key 1⟩

/-- The generator of `V_λ` is not zero. -/
theorem generator_ne_zero : Completion.generator W lam hlam ≠ 0 := by
  obtain ⟨f, -, hf⟩ := coord_generator W lam hlam
  intro h
  rw [h, map_zero] at hf
  exact zero_ne_one hf

/-! ### The tensor product is over the Laurent polynomials -/

/-- In `V_λ` the tensor product is taken over `ℤ[q, q⁻¹]`, with `q` acting on `ℤ((q))` as the
series `q`: `1 ⊗ q v_λ` is the multiple `q v_λ` of the generator, and this is not `q⁻¹ v_λ`. -/
theorem one_tmul_X_smul_integralVector :
    ((1 : LaurentSeries ℤ) ⊗ₜ
        ((⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ : laurentSubalgebra ℤ ℚ) •
          integralVector W lam hlam) : Completion.asModule W lam hlam) =
      (HahnSeries.single 1 1 : LaurentSeries ℤ) • Completion.generator W lam hlam ∧
    (HahnSeries.single 1 1 : LaurentSeries ℤ) • Completion.generator W lam hlam ≠
      (HahnSeries.single (-1) 1 : LaurentSeries ℤ) • Completion.generator W lam hlam := by
  unfold Completion.generator
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  refine ⟨?_, fun h => ?_⟩
  · rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, algebraMap_X]
  · obtain ⟨f, hf, -⟩ := coord_generator W lam hlam
    have h1 := congrArg f h
    rw [hf, hf] at h1
    have h2 := congrArg (fun s : LaurentSeries ℤ => s.coeff 1) h1
    simp at h2

/-- The scalars `ℤ[q, q⁻¹]` pass through the tensor product: `s ⊗ a x = a s ⊗ x`. -/
theorem tmul_smul (a : laurentSubalgebra ℤ ℚ) (s : LaurentSeries ℤ)
    (x : integralForm W lam hlam) :
    (s ⊗ₜ (a • x) : Completion.asModule W lam hlam) =
      (algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ) a * s) ⊗ₜ x := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]

/-! ### Integers, Laurent polynomials and Laurent series -/

/-- The generator of `V_λ` is not divisible by `2`: the coefficients of `V_λ` are integers. -/
theorem not_exists_two_smul_eq_generator :
    ¬ ∃ x : Completion.asModule W lam hlam, (2 : LaurentSeries ℤ) • x = Completion.generator W lam hlam := by
  obtain ⟨f, -, hf⟩ := coord_generator W lam hlam
  rintro ⟨x, hx⟩
  rw [← hx, map_smul, smul_eq_mul] at hf
  exact two_mul_laurentSeries_ne_one _ hf

/-- The generator of `V_λ` is divisible by `q + 1`, a unit of `ℤ((q))`. -/
theorem exists_single_add_one_smul_eq_generator :
    ∃ x : Completion.asModule W lam hlam,
      (HahnSeries.single 1 1 + 1 : LaurentSeries ℤ) • x = Completion.generator W lam hlam := by
  obtain ⟨u, hu⟩ := isUnit_laurentSeries_single_add_one
  refine ⟨((u⁻¹ : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) • Completion.generator W lam hlam, ?_⟩
  rw [← hu, smul_smul, Units.mul_inv, one_smul]

/-- In Lusztig's form `V_λ^ℤ`, before the extension of scalars, the highest weight vector is
not divisible by `q + 1`. -/
theorem not_exists_X_add_one_smul_eq_vector :
    ¬ ∃ x ∈ integralForm W lam hlam, ((RatFunc.X : RatFunc ℚ) + 1) • x = vector W lam hlam := by
  rintro ⟨x, hx, h⟩
  have hne : (RatFunc.X : RatFunc ℚ) + 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (RatFunc.eval (RingHom.id ℚ) 0) h0
    simp [RatFunc.eval_add, RatFunc.eval_X, RatFunc.eval_one, RatFunc.eval_zero] at h1
  have hx' : x = ((RatFunc.X : RatFunc ℚ) + 1)⁻¹ • vector W lam hlam := by
    rw [← h, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hx'] at hx
  exact inv_X_add_one_notMem_laurentSubalgebra ℤ transcendental_int_ratFunc_X
    ((RootForm.smul_vector_mem_dividedPowerSpan_iff C (labels W lam) _ _).1 hx)

/-! ### Lusztig's form of the quantum group and its action -/

/-- The divided powers `E_i^(n)` lie in `U_q^ℤ`. -/
theorem dividedPower_E_mem_dividedPowerForm (i : I) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n ∈ W.dividedPowerForm :=
  Algebra.subset_adjoin (Or.inl ⟨i, n, rfl⟩)

/-- The divided powers `F_i^(n)` lie in `U_q^ℤ`. -/
theorem dividedPower_F_mem_dividedPowerForm (i : I) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n ∈ W.dividedPowerForm :=
  Algebra.subset_adjoin (Or.inr ⟨i, n, rfl⟩)

/-- `U_q^ℤ` lies in Lusztig's form of the quantum group with the torus, the subalgebra over
`ℤ[q, q⁻¹]` generated by the divided powers and the elements `q ^ h`. -/
theorem dividedPowerForm_le_lusztigForm :
    W.dividedPowerForm ≤ Uq.lusztigForm ℤ ℚ W.torusDatum :=
  adjoin_le_lusztigForm C W.torusDatum subset_rfl

/-- `V_λ^ℤ = U_q^ℤ v_λ`: Lusztig's form of `V(λ)`, spanned by `v_λ` under the divided powers of
the `F_i`, is the set of the vectors `u v_λ` with `u` in `U_q^ℤ`. -/
theorem mem_integralForm_iff_exists_smul_vector (x : IntegrableModule W lam hlam) :
    x ∈ integralForm W lam hlam ↔ ∃ u ∈ W.dividedPowerForm, u • vector W lam hlam = x :=
  mem_integralForm_iff_exists_rep C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) x

/-- The divided power `E_i^(s)` as an element of Lusztig's form `U_q^ℤ`. -/
noncomputable def dividedE (i : I) (s : ℕ) : W.dividedPowerForm :=
  ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s,
    dividedPower_E_mem_dividedPowerForm W i s⟩

/-- The divided power `F_i^(s)` as an element of Lusztig's form `U_q^ℤ`. -/
noncomputable def dividedF (i : I) (s : ℕ) : W.dividedPowerForm :=
  ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s,
    dividedPower_F_mem_dividedPowerForm W i s⟩

/-- The representation `V_λ` sends an element `u` of `U_q^ℤ` to the operator
`s ⊗ x ↦ s ⊗ u x` of `ℤ((q)) ⊗_A V_λ^ℤ`. -/
theorem completion_apply_tmul (u : W.dividedPowerForm) (s : LaurentSeries ℤ)
    (x : integralForm W lam hlam) :
    Completion W lam hlam u (s ⊗ₜ x) = s ⊗ₜ integralFormRep W lam hlam u x :=
  rfl

/-- On the module of `V_λ` an element `u` of `U_q^ℤ` acts by its operator in the
representation. -/
theorem smul_eq_completion_apply (u : W.dividedPowerForm) (x : Completion.asModule W lam hlam) :
    u • x = Completion W lam hlam u x :=
  rfl

/-- On `V_λ` an element `u` of `U_q^ℤ` acts by its operator: `u • (s ⊗ x) = s ⊗ u x`. -/
theorem smul_tmul_completion (u : W.dividedPowerForm) (s : LaurentSeries ℤ)
    (x : integralForm W lam hlam) :
    u • (s ⊗ₜ x : Completion.asModule W lam hlam) = s ⊗ₜ integralFormRep W lam hlam u x :=
  rfl

/-- The action of `U_q^ℤ` on `V_λ` commutes with the scalars `ℤ((q))`. -/
theorem smul_comm_completion (u : W.dividedPowerForm) (s : LaurentSeries ℤ)
    (x : Completion.asModule W lam hlam) : u • s • x = s • u • x :=
  map_smul (Completion W lam hlam u) s x

/-- On `V_λ^ℤ` an element `u` of Lusztig's form of the quantum group acts as it does on
`V(λ)`. -/
theorem coe_integralFormRep (u : W.dividedPowerForm)
    (x : integralForm W lam hlam) :
    (integralFormRep W lam hlam u x : IntegrableModule W lam hlam) =
      (u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum) •
        (x : IntegrableModule W lam hlam) :=
  rfl

/-- `V_λ^ℤ = U_q^ℤ v_λ`: every vector of Lusztig's form of `V(λ)` is `u v_λ` for some `u` in
Lusztig's form of the quantum group. -/
theorem exists_integralFormRep_integralVector (x : integralForm W lam hlam) :
    ∃ u : W.dividedPowerForm,
      integralFormRep W lam hlam u (integralVector W lam hlam) = x := by
  obtain ⟨u, hu, hux⟩ := (mem_integralForm_iff_exists_rep C (labels W lam) W.torusDatum
    (eval_torus_root W lam hlam) (x : IntegrableModule W lam hlam)).1 x.2
  exact ⟨⟨u, hu⟩, Subtype.ext hux⟩

/-- The generator is a highest weight vector: the divided powers `E_i^(s)`, `s ≥ 1`, kill
`v_λ`. -/
theorem dividedE_smul_generator (i : I) {s : ℕ} (hs : s ≠ 0) :
    dividedE W i s • Completion.generator W lam hlam = 0 := by
  have h0 : integralFormRep W lam hlam (dividedE W i s) (integralVector W lam hlam) = 0 := by
    apply Subtype.ext
    rw [coe_integralFormRep]
    exact rep_dividedPower_E_vector C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)
      i hs
  unfold Completion.generator
  rw [smul_tmul_completion, h0, TensorProduct.tmul_zero]

/-- The generator has weight `λ`: `E_i F_i v_λ = [⟨h_i, λ⟩]_{q_i} v_λ`, the quantum integer at
`q_i = q ^ d_i`, a Laurent polynomial read as a Laurent series. -/
theorem dividedE_smul_dividedF_smul_generator (i : I) :
    dividedE W i 1 • dividedF W i 1 • Completion.generator W lam hlam =
      algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ)
          ⟨qInt (genericParameter ℚ ^ C.d i) (W.coroot i lam),
            RootForm.qInt_X_pow_mem_laurentSubalgebra _ _⟩ •
        Completion.generator W lam hlam := by
  have h0 : integralFormRep W lam hlam (dividedE W i 1)
      (integralFormRep W lam hlam (dividedF W i 1) (integralVector W lam hlam)) =
      (⟨qInt (genericParameter ℚ ^ C.d i) (W.coroot i lam),
        RootForm.qInt_X_pow_mem_laurentSubalgebra _ _⟩ : laurentSubalgebra ℤ ℚ) •
        integralVector W lam hlam := by
    apply Subtype.ext
    rw [coe_integralFormRep, coe_integralFormRep]
    have hE : ((dividedE W i 1 : W.dividedPowerForm) :
        Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum) =
        Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i := dividedPower_one _ _
    have hF : ((dividedF W i 1 : W.dividedPowerForm) :
        Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum) =
        Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i := dividedPower_one _ _
    rw [hE, hF]
    have hn : ((labels W lam i : ℕ) : ℤ) = W.coroot i lam := Int.toNat_of_nonneg (hlam i)
    rw [← hn]
    have h := RootForm.opE_theta_smul_vector C (labels W lam) i
    rw [← opF_apply, ← rep_F C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i,
      ← rep_E C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i] at h
    exact h
  unfold Completion.generator
  rw [smul_tmul_completion, smul_tmul_completion, h0, tmul_smul, TensorProduct.smul_tmul',
    smul_eq_mul]

/-- The string of the generator in direction `i`: `F_i^(s) v_λ = 0` exactly when
`s > ⟨h_i, λ⟩`. -/
theorem dividedF_smul_generator_eq_zero_iff (i : I) (s : ℕ) :
    dividedF W i s • Completion.generator W lam hlam = 0 ↔ W.coroot i lam < s := by
  have hn : labels W lam i < s ↔ W.coroot i lam < s := by
    unfold labels
    have := hlam i
    omega
  have h0 : integralFormRep W lam hlam (dividedF W i s) (integralVector W lam hlam) = 0 ↔
      labels W lam i < s := by
    rw [← rep_dividedPower_F_vector_eq_zero_iff C (labels W lam) W.torusDatum
      (eval_torus_root W lam hlam) i s]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  unfold Completion.generator
  rw [smul_tmul_completion, ← hn, ← h0]
  constructor
  · intro h
    exact one_tmul_injective W lam hlam (h.trans (TensorProduct.tmul_zero _ _).symm)
  · intro h
    rw [h, TensorProduct.tmul_zero]

/-- The generator generates `V_λ` as a representation: the vectors `u v_λ`, with `u` in
Lusztig's form of the quantum group, span `V_λ` over `ℤ((q))`. -/
theorem span_smul_generator :
    Submodule.span (LaurentSeries ℤ)
      (Set.range fun u : W.dividedPowerForm => u • Completion.generator W lam hlam) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul s y =>
    obtain ⟨u, hu⟩ := exists_integralFormRep_integralVector W lam hlam y
    have e : (s ⊗ₜ y : Completion.asModule W lam hlam) = s • u • Completion.generator W lam hlam := by
      unfold Completion.generator
      rw [smul_tmul_completion, hu, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨u, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

/-! ### The trivial module and the modules of `𝔰𝔩₂` -/

/-- When `⟨h_i, λ⟩ = 0` for all `i`, the module `V_λ` is the line through its generator. -/
theorem exists_smul_generator_of_eq_zero (h0 : ∀ i, W.coroot i lam = 0)
    (x : Completion.asModule W lam hlam) :
    ∃ s : LaurentSeries ℤ, x = s • Completion.generator W lam hlam := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul s y =>
    obtain ⟨a, ha, hy⟩ := (RootForm.mem_dividedPowerSpan_iff_of_eq_zero C (labels W lam) _
      (fun i => congrArg Int.toNat (h0 i)) (y : IntegrableModule W lam hlam)).1 y.2
    have hy' : y = (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ) • integralVector W lam hlam :=
      Subtype.ext hy
    refine ⟨algebraMap (laurentSubalgebra ℤ ℚ) (LaurentSeries ℤ) ⟨a, ha⟩ * s, ?_⟩
    rw [hy', tmul_smul]
    unfold Completion.generator
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by rw [hs, ht, add_smul]⟩

/-- For `𝔰𝔩₂` and the weight `m`, the vectors `F^(k) v_λ`, `0 ≤ k ≤ m`, form a basis of `V_m`
over `ℤ((q))`, which begins with the generator `v_λ`. -/
theorem exists_basis_completion_sl2 (m : ℕ) (hm : WeightLattice.sl2.IsDominant (m : ℤ)) :
    ∃ B : Module.Basis (Fin (m + 1)) (LaurentSeries ℤ)
        (Completion.asModule WeightLattice.sl2 (m : ℤ) hm),
      B 0 = Completion.generator WeightLattice.sl2 (m : ℤ) hm ∧
      ∀ k : Fin (m + 1), B k =
        dividedF WeightLattice.sl2 0 k • Completion.generator WeightLattice.sl2 (m : ℤ) hm := by
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin (m + 1)) (laurentSubalgebra ℤ ℚ)
      (integralForm WeightLattice.sl2 (m : ℤ) hm),
      ∀ k, (B k : IntegrableModule WeightLattice.sl2 (m : ℤ) hm) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
          (CartanDatum.typeA 1).d 0) (LusztigAlgebraB.theta (CartanDatum.typeA 1) 0) k •
            vector WeightLattice.sl2 (m : ℤ) hm :=
    RootForm.exists_basis_dividedPowerSpan_of_subsingleton
      (CartanDatum.typeA 1) (fun _ => m) (laurentSubalgebra ℤ ℚ) (X_mem_laurentSubalgebra ℤ)
      (inv_X_mem_laurentSubalgebra ℤ) 0
  refine ⟨Algebra.TensorProduct.basis (LaurentSeries ℤ) B, ?_, fun k => ?_⟩
  · rw [Algebra.TensorProduct.basis_apply]
    unfold Completion.generator
    congr 1
    apply Subtype.ext
    rw [hB 0, Fin.val_zero, dividedPower_zero, one_smul]
    rfl
  · rw [Algebra.TensorProduct.basis_apply]
    unfold Completion.generator
    rw [smul_tmul_completion]
    congr 1
    apply Subtype.ext
    rw [hB k, coe_integralFormRep]
    exact (rep_dividedPower_F (CartanDatum.typeA 1) (labels WeightLattice.sl2 (m : ℤ))
      WeightLattice.sl2.torusDatum (eval_torus_root WeightLattice.sl2 (m : ℤ) hm) 0 k _).symm

/-- For `𝔰𝔩₂` and the weight `m`, the module `V_m` has rank `m + 1` over `ℤ((q))`. -/
theorem finrank_completion_sl2 (m : ℕ) (hm : WeightLattice.sl2.IsDominant (m : ℤ)) :
    Module.finrank (LaurentSeries ℤ) (Completion.asModule WeightLattice.sl2 (m : ℤ) hm) = m + 1 := by
  obtain ⟨B, -⟩ := exists_basis_completion_sl2 m hm
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- For `𝔰𝔩₂` and the weight `1`, the generator comes back from `F v_λ`: some `u` in `U_q^ℤ`
has `u F v_λ = v_λ`, namely `u = E`.  The divided powers of `F` alone generate no such `u`. -/
theorem exists_smul_F_smul_generator_sl2 (hm : WeightLattice.sl2.IsDominant (1 : ℤ)) :
    ∃ u w : WeightLattice.sl2.dividedPowerForm,
      (w : Uq (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum) =
        Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0 ∧
      u • w • Completion.generator WeightLattice.sl2 (1 : ℤ) hm =
        Completion.generator WeightLattice.sl2 (1 : ℤ) hm := by
  refine ⟨dividedE WeightLattice.sl2 0 1, dividedF WeightLattice.sl2 0 1,
    dividedPower_one _ _, ?_⟩
  rw [dividedE_smul_dividedF_smul_generator]
  have h1 : (⟨qInt (genericParameter ℚ ^ (CartanDatum.typeA 1).d 0)
      (WeightLattice.sl2.coroot 0 (1 : ℤ)), RootForm.qInt_X_pow_mem_laurentSubalgebra _ _⟩ :
      laurentSubalgebra ℤ ℚ) = 1 :=
    Subtype.ext (qInt_one _)
  rw [h1, map_one, one_smul]

end IntegrableCompletionSanity

end QuantumGroup
