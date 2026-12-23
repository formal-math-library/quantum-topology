import Canon.Topology.Knot.Kontsevich.KZOneForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tests of the Knizhnik–Zamolodchikov 1-forms

* the configuration space: its points are the injective tuples, it is open in `ℂⁿ`, `(2, 0)`
  lies in `X_2`, `(1, 0, 1)` does not lie in `X_3`, and `X_1` is the whole line;
* `ω_ij` is the logarithmic differential of `z_i - z_j`: the differential of `z_i - z_j` is
  `(z_i - z_j) ω_ij`, and `ω_ij` is the differential of `log (z_i - z_j)` where the principal
  branch of the logarithm is differentiable;
* values at points that are built: at the point `(2, 0)` of `X_2` the form `ω_01` takes the
  value `1` on the vector `(3, 1)`, and at the point `(0, 1, 3)` of `X_3` the form `ω_12` takes the
  value `-1` on the vector `(7, 4, 2)`;
* `ω_ij` vanishes at no point of `X_n`: its value on the `i`-th basis vector is the inverse of
  `z_i - z_j`;
* `ω_ij` is continuous on `X_n`, `ω_ji = ω_ij`, `ω_ij` is invariant under translations of the
  plane and homogeneous of degree `-1`;
* the Arnold relation `ω_ij ∧ ω_jk + ω_jk ∧ ω_ki + ω_ki ∧ ω_ij = 0`.
-/

namespace KnizhnikZamolodchikov.OneFormSanity

open Set

/-- Property. The points of the configuration space are the injective tuples. -/
theorem mem_configurationSpace_iff_injective {n : ℕ} (z : Fin n → ℂ) :
    z ∈ configurationSpace n ↔ Function.Injective z :=
  ⟨fun hz i j h => by_contra fun hne => hz i j hne h, fun hinj _ _ hne h => hne (hinj h)⟩

/-- Property. The configuration space is open in `ℂⁿ`. -/
theorem isOpen_configurationSpace (n : ℕ) : IsOpen (configurationSpace n) := by
  have h : configurationSpace n = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {z : Fin n → ℂ | z i ≠ z j} := by
    ext z
    simp only [configurationSpace, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- Example. The pair `(2, 0)` is a point of `X_2`. -/
theorem mem_configurationSpace_two : (![2, 0] : Fin 2 → ℂ) ∈ configurationSpace 2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Non-example. The triple `(1, 0, 1)` is not a point of `X_3`: its first and last entries
agree. -/
theorem not_mem_configurationSpace_three : (![1, 0, 1] : Fin 3 → ℂ) ∉ configurationSpace 3 :=
  fun h => h 0 2 (by decide) rfl

/-- Value. The configuration space of one point is the whole line. -/
theorem configurationSpace_one : configurationSpace 1 = univ :=
  eq_univ_of_forall fun _ i j hij => (hij (Subsingleton.elim i j)).elim

/-- Value. At the point `z` the form `ω_ij` sends the vector `v` to
`(v_i - v_j) / (z_i - z_j)`. -/
theorem oneForm_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n)
    (v : Fin n → ℂ) : oneForm i j hij z v = (v i - v j) / (z.1 i - z.1 j) := by
  simp [oneForm, div_eq_inv_mul]

/-- Example and value. The pair `(2, 0)` is a point of `X_2`, and at this point the form `ω_01`
takes the value `(3 - 1) / (2 - 0) = 1` on the vector `(3, 1)`. -/
theorem exists_oneForm_two_zero (h01 : (0 : Fin 2) ≠ 1) :
    ∃ z : configurationSpace 2, z.1 = ![2, 0] ∧ oneForm 0 1 h01 z ![3, 1] = 1 := by
  refine ⟨⟨![2, 0], mem_configurationSpace_two⟩, rfl, ?_⟩
  rw [oneForm_apply]
  norm_num

/-- Example and value. The triple `(0, 1, 3)` is a point of `X_3`, and at this point the form
`ω_12` takes the value `(4 - 2) / (1 - 3) = -1` on the vector `(7, 4, 2)`. -/
theorem exists_oneForm_three (h12 : (1 : Fin 3) ≠ 2) :
    ∃ z : configurationSpace 3, z.1 = ![0, 1, 3] ∧ oneForm 1 2 h12 z ![7, 4, 2] = -1 := by
  refine ⟨⟨![0, 1, 3], fun i j hij => ?_⟩, rfl, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [oneForm_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Value. On the `i`-th basis vector the form `ω_ij` takes the value `1 / (z_i - z_j)`. -/
theorem oneForm_single {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n) :
    oneForm i j hij z (Pi.single i 1) * (z.1 i - z.1 j) = 1 := by
  rw [oneForm_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero,
    div_mul_cancel₀ _ (sub_ne_zero.2 (z.2 i j hij))]

/-- Property. The form `ω_ij` vanishes at no point of `X_n`, since `z_i - z_j` has no zero
there. -/
theorem oneForm_ne_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n) :
    oneForm i j hij z ≠ 0 := fun h => by
  have h1 := oneForm_single i j hij z
  rw [h, _root_.zero_apply, zero_mul] at h1
  exact zero_ne_one h1

/-- Property. The form `ω_ij` is the logarithmic differential of `z_i - z_j`: the differential
of the function `z_i - z_j` at a point `z` of `X_n` is `(z_i - z_j) ω_ij`. -/
theorem hasFDerivAt_sub {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n) :
    HasFDerivAt (fun w : Fin n → ℂ => w i - w j) ((z.1 i - z.1 j) • oneForm i j hij z) z.1 := by
  have h : (z.1 i - z.1 j) • oneForm i j hij z =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j := by
    rw [oneForm, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (z.2 i j hij)), one_smul]
  rw [h]
  exact (hasFDerivAt_apply i z.1).sub (hasFDerivAt_apply j z.1)

/-- Property. The form `ω_ij` is `d log (z_i - z_j)`: at a point `z` of `X_n` where `z_i - z_j`
is not a negative real number, `ω_ij` is the differential of the principal branch of
`log (z_i - z_j)`. -/
theorem hasFDerivAt_log_sub {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n)
    (hz : z.1 i - z.1 j ∈ Complex.slitPlane) :
    HasFDerivAt (fun w : Fin n → ℂ => Complex.log (w i - w j)) (oneForm i j hij z) z.1 :=
  ((hasFDerivAt_apply i z.1).sub (hasFDerivAt_apply j z.1)).clog hz

/-- Property. The form `ω_ij` depends continuously on the point of `X_n`. -/
theorem continuous_oneForm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Continuous (oneForm i j hij) := by
  have h : Continuous fun z : configurationSpace n => (z.1 i - z.1 j)⁻¹ :=
    (((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_apply j).comp continuous_subtype_val)).inv₀
      fun z => sub_ne_zero.2 (z.2 i j hij)
  exact h.smul continuous_const

/-- Property. The forms `ω_ij` and `ω_ji` are equal. -/
theorem oneForm_symm {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n) :
    oneForm j i hij.symm z = oneForm i j hij z := by
  ext v
  rw [oneForm_apply, oneForm_apply, ← neg_sub (v i) (v j), ← neg_sub (z.1 i) (z.1 j),
    neg_div_neg_eq]

/-- Property. The form `ω_ij` is invariant under translations of the plane. -/
theorem oneForm_translate {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n)
    (c : ℂ) (h : (fun l => z.1 l + c) ∈ configurationSpace n) :
    oneForm i j hij ⟨fun l => z.1 l + c, h⟩ = oneForm i j hij z := by
  ext v
  rw [oneForm_apply, oneForm_apply, add_sub_add_right_eq_sub]

/-- Property. The form `ω_ij` is homogeneous of degree `-1`: multiplying the points by `t ≠ 0`
divides it by `t`. -/
theorem oneForm_smul {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : configurationSpace n) (t : ℂ)
    (h : (fun l => t * z.1 l) ∈ configurationSpace n) :
    oneForm i j hij ⟨fun l => t * z.1 l, h⟩ = t⁻¹ • oneForm i j hij z := by
  ext v
  rw [_root_.smul_apply, oneForm_apply, oneForm_apply, ← mul_sub, smul_eq_mul,
    div_mul_eq_div_div_swap, inv_mul_eq_div, div_div, mul_comm]

/-- Property (the Arnold relation). For three distinct indices,
`ω_ij ∧ ω_jk + ω_jk ∧ ω_ki + ω_ki ∧ ω_ij = 0`, where `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)`. -/
theorem arnold_relation {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (z : configurationSpace n) (u v : Fin n → ℂ) :
    (oneForm i j hij z u * oneForm j k hjk z v - oneForm i j hij z v * oneForm j k hjk z u) +
      (oneForm j k hjk z u * oneForm k i hki z v - oneForm j k hjk z v * oneForm k i hki z u) +
      (oneForm k i hki z u * oneForm i j hij z v - oneForm k i hki z v * oneForm i j hij z u) =
      0 := by
  have h1 : z.1 i - z.1 j ≠ 0 := sub_ne_zero.2 (z.2 i j hij)
  have h2 : z.1 j - z.1 k ≠ 0 := sub_ne_zero.2 (z.2 j k hjk)
  have h3 : z.1 k - z.1 i ≠ 0 := sub_ne_zero.2 (z.2 k i hki)
  simp only [oneForm_apply]
  field_simp
  ring

end KnizhnikZamolodchikov.OneFormSanity
