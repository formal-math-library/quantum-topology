import Canon.Other.Proofs.Lemmas.Algebra.Adic.Span
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Coordinates

/-!
# Exponentials in the completed tensor powers of `U_ℏ`

The class of a series is the sum of the classes of its coefficients. Hence the exponential of
`y` moves an element past it as the classes of the exponents do, and the exponential of a sum of
commuting classes is the product of the exponentials.

## Main statements

* `Canon.FormalQuantumGroup.tensorPower_separated`: the tensor powers are separated.
* `Canon.FormalQuantumGroup.semiconjBy_tensorMk_expSeries`: exponentials moved past elements.
* `Canon.FormalQuantumGroup.hasAdicSum_tensorMk_expSeries`: the expansion of an exponential.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- No non-zero element of a completed tensor power is divisible by every power of `ℏ`. -/
theorem tensorPower_separated (x : TensorPower a d n)
    (h : ∀ N : ℕ, ∃ y, x = (X : PowerSeries k) ^ N • y) : x = 0 := by
  refine (isAdicComplete_tensorPower (a := a) (d := d) (n := n)).toIsHausdorff.haus x fun N ↦ ?_
  obtain ⟨y, rfl⟩ := h N
  rw [SModEq.zero, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The class of a symbol in a leg is the leg of its class. -/
theorem relConst_single (i : Fin n) (x : Free I k) :
    relConst d a (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) i x) =
      tensorLeg a d i (mk a d (C x)) := by
  rw [tensorLeg_mk, legSeries_C_apply]
  rfl

/-- The class of a series is the sum of the classes of its coefficients times the powers of
`ℏ`. -/
theorem hasAdicSum_relConst_coeff (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    HasAdicSum (X : PowerSeries k)
      (fun m ↦ (X : PowerSeries k) ^ m • relConst d a (coeff m u)) (tensorMk a d u) := by
  refine hasAdicSum_pow_smul fun N ↦ ?_
  have h : (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ N ∣
      u - ∑ m ∈ Finset.range N, X ^ m * C (coeff m u) := by
    refine X_pow_dvd_iff.2 fun j hj ↦ ?_
    rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single j (fun m _ hmj ↦ ?_)
      (fun hh ↦ absurd (Finset.mem_range.2 hj) hh)]
    · simp
    · rw [coeff_X_pow_mul']
      split_ifs with hle
      · rw [coeff_C, if_neg (by omega)]
      · rfl
  obtain ⟨v, hv⟩ := h
  refine ⟨tensorMk a d v, ?_⟩
  rw [X_pow_smul_tensorMk, ← hv, map_sub, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ X_pow_smul_tensorMk m _

/-- The exponential of a sum of commuting classes. -/
theorem tensorMk_expSeries_add {y y' : ⨂[k] _ : Fin n, Free I k}
    (h : Commute (relConst d a y) (relConst d a y')) :
    tensorMk a d (expSeries (k := k) (y + y')) =
      tensorMk a d (expSeries (k := k) y) * tensorMk a d (expSeries (k := k) y') := by
  rw [← map_mul]
  refine tensorMk_congr d a ?_
  rw [map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply,
    map_add, expSeries_add_of_commute h]

/-- An exponential as the sum of the powers of the class of its exponent over their factorials. -/
theorem hasAdicSum_tensorMk_expSeries (y : ⨂[k] _ : Fin n, Free I k) :
    HasAdicSum (X : PowerSeries k)
      (fun m ↦ (X : PowerSeries k) ^ m •
        (algebraMap ℚ k ((m.factorial : ℚ)⁻¹) • relConst d a y ^ m))
      (tensorMk a d (expSeries (k := k) y)) := by
  convert hasAdicSum_relConst_coeff (a := a) (d := d) (expSeries (k := k) y) using 2 with m
  rw [expSeries, coeff_mk, map_smul, map_pow]

/-- If the class of `x` moves past `z` to that of `y` then so do the exponentials. -/
theorem semiconjBy_tensorMk_expSeries {x y : ⨂[k] _ : Fin n, Free I k} {z : TensorPower a d n}
    (h : SemiconjBy z (relConst d a y) (relConst d a x)) :
    SemiconjBy z (tensorMk a d (expSeries (k := k) y)) (tensorMk a d (expSeries (k := k) x)) := by
  have hl := (hasAdicSum_tensorMk_expSeries (a := a) (d := d) y).map
    (LinearMap.mulLeft (PowerSeries k) z)
  have hr := (hasAdicSum_tensorMk_expSeries (a := a) (d := d) x).map
    (LinearMap.mulRight (PowerSeries k) z)
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_smul_comm, smul_mul_assoc]
    at hl hr
  simp only [(h.pow_right _).eq] at hl
  exact hl.unique tensorPower_separated hr

/-- The exponential of a multiple of the unit is a scalar. -/
theorem tensorMk_expSeries_smul_one (c : k) :
    tensorMk a d (expSeries (k := k) (c • (1 : ⨂[k] _ : Fin n, Free I k))) =
      algebraMap (PowerSeries k) (TensorPower a d n)
        ((QuantumGroup.formalExp c : (PowerSeries k)ˣ) : PowerSeries k) := by
  rw [expSeries_smul_one]
  rfl

/-- `K γ` in a leg is the exponential of its exponent in that leg. -/
theorem tensorLeg_K [Fintype I] (i : Fin n) (γ : I →₀ ℤ) :
    tensorLeg a d i (K a d γ) = tensorMk a d (expSeries (k := k)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) i
        (cartanSymbol d γ))) := by
  rw [K_eq_mk, tensorLeg_mk, legSeries, mapAlgHom_expSeries_apply]

end Canon.FormalQuantumGroup

end
