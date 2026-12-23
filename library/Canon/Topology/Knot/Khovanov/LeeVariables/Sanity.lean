import Canon.Topology.Knot.Khovanov.LeeVariables
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Tests for Lee's change of variables

The three components of `Khovanov.Lee.changeOfVariables` are tested against Lee's tables: the
values of the perturbed multiplication and comultiplication on the basis `1`, `x` and on the basis
`a`, `b`, the algebra laws of the perturbed multiplication (it is the product of `ℚ[x]/(x² - 1)`),
and the expansions of the mixed monomials in `a` and `b`.
-/

namespace LeeVariablesSanity

open scoped TensorProduct DualNumber

open Khovanov.Lee

/-- Value: the perturbed multiplication of `u` and `v` is their product in `ℚ[ε]` plus the product
of their `ε`-coefficients, so that `ε` squares to `1` instead of `0`. -/
theorem mul_tmul (u v : ℚ[ε]) :
    changeOfVariables.1 (u ⊗ₜ[ℚ] v) = u * v + (u.snd * v.snd) • (1 : ℚ[ε]) := by
  simp [changeOfVariables, phiMul]

/-- Value: the perturbed comultiplication of `r + s ε` is
`r (1 ⊗ ε + ε ⊗ 1) + s (ε ⊗ ε) + s (1 ⊗ 1)`. -/
theorem comul_apply (u : ℚ[ε]) :
    changeOfVariables.2.1 u = u.fst • ((1 : ℚ[ε]) ⊗ₜ[ℚ] ε + ε ⊗ₜ[ℚ] 1) +
      u.snd • ((ε : ℚ[ε]) ⊗ₜ[ℚ] ε) + u.snd • ((1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε])) := by
  simp [changeOfVariables, phiComul, unperturbedComul]

/-- Value: the first basis vector is `a = x + 1`. -/
theorem basis_zero : changeOfVariables.2.2 0 = ε + 1 := by
  simp [changeOfVariables, abVector]

/-- Value: the second basis vector is `b = x - 1`. -/
theorem basis_one : changeOfVariables.2.2 1 = ε - 1 := by
  simp [changeOfVariables, abVector]

/-- Value: `m^(Φ+d)(x ⊗ x) = 1`, where Khovanov's multiplication gives `0`. -/
theorem mul_eps_eps : changeOfVariables.1 ((ε : ℚ[ε]) ⊗ₜ[ℚ] ε) = 1 := by
  rw [mul_tmul]
  ext <;> simp

/-- Value: `m^(Φ+d)(1 ⊗ 1) = 1`. -/
theorem mul_one_one : changeOfVariables.1 ((1 : ℚ[ε]) ⊗ₜ[ℚ] 1) = 1 := by
  rw [mul_tmul]
  ext <;> simp

/-- Value: `m^(Φ+d)(1 ⊗ x) = x`. -/
theorem mul_one_eps : changeOfVariables.1 ((1 : ℚ[ε]) ⊗ₜ[ℚ] ε) = ε := by
  rw [mul_tmul]
  ext <;> simp

/-- Value: `Δ^(Φ+d)(1) = 1 ⊗ x + x ⊗ 1`. -/
theorem comul_one :
    changeOfVariables.2.1 1 = (1 : ℚ[ε]) ⊗ₜ[ℚ] ε + (ε : ℚ[ε]) ⊗ₜ[ℚ] 1 := by
  rw [comul_apply]
  simp

/-- Value: `Δ^(Φ+d)(x) = x ⊗ x + 1 ⊗ 1`. -/
theorem comul_eps :
    changeOfVariables.2.1 ε = (ε : ℚ[ε]) ⊗ₜ[ℚ] ε + (1 : ℚ[ε]) ⊗ₜ[ℚ] 1 := by
  rw [comul_apply]
  simp

/-- Lee's table: `m^(Φ+d)(a ⊗ a) = 2a`. -/
theorem mul_a_a : changeOfVariables.1 (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 0) =
    (2 : ℚ) • changeOfVariables.2.2 0 := by
  rw [mul_tmul, basis_zero]
  ext <;> simp <;> norm_num

/-- Lee's table: `m^(Φ+d)(a ⊗ b) = 0`. -/
theorem mul_a_b :
    changeOfVariables.1 (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1) = 0 := by
  rw [mul_tmul, basis_zero, basis_one]
  ext <;> simp

/-- Lee's table: `m^(Φ+d)(b ⊗ a) = 0`. -/
theorem mul_b_a :
    changeOfVariables.1 (changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 0) = 0 := by
  rw [mul_tmul, basis_zero, basis_one]
  ext <;> simp

/-- Lee's table: `m^(Φ+d)(b ⊗ b) = -2b`. -/
theorem mul_b_b : changeOfVariables.1 (changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 1) =
    (-2 : ℚ) • changeOfVariables.2.2 1 := by
  rw [mul_tmul, basis_one]
  ext <;> simp <;> norm_num

/-- Lee's table: `Δ^(Φ+d)(a) = a ⊗ a`. -/
theorem comul_a : changeOfVariables.2.1 (changeOfVariables.2.2 0) =
    changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 0 := by
  rw [comul_apply, basis_zero]
  simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- Lee's table: `Δ^(Φ+d)(b) = b ⊗ b`. -/
theorem comul_b : changeOfVariables.2.1 (changeOfVariables.2.2 1) =
    changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 1 := by
  rw [comul_apply, basis_one]
  simp [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- Non-example: Khovanov's unperturbed multiplication is not diagonal in the variables `a`, `b`:
`m(a ⊗ b) = -1`, not `0`. -/
theorem unperturbed_mul_a_b :
    LinearMap.mul' ℚ ℚ[ε] (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1) = -1 ∧
      LinearMap.mul' ℚ ℚ[ε] (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1) ≠ 0 := by
  have h : LinearMap.mul' ℚ ℚ[ε] (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1) = -1 := by
    rw [basis_zero, basis_one, LinearMap.mul'_apply]
    ext <;> simp
  refine ⟨h, ?_⟩
  rw [h]
  intro h0
  have := congrArg TrivSqZeroExt.fst h0
  simp at this

/-- Property: the perturbed multiplication is commutative. -/
theorem mul_comm (u v : ℚ[ε]) :
    changeOfVariables.1 (u ⊗ₜ[ℚ] v) = changeOfVariables.1 (v ⊗ₜ[ℚ] u) := by
  rw [mul_tmul, mul_tmul, _root_.mul_comm u v, _root_.mul_comm u.snd v.snd]

/-- Property: `1` is a unit of the perturbed multiplication. -/
theorem mul_one_left (u : ℚ[ε]) : changeOfVariables.1 ((1 : ℚ[ε]) ⊗ₜ[ℚ] u) = u := by
  rw [mul_tmul]
  ext <;> simp

/-- Property: the perturbed multiplication is associative. -/
theorem mul_assoc (u v w : ℚ[ε]) :
    changeOfVariables.1 (changeOfVariables.1 (u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w) =
      changeOfVariables.1 (u ⊗ₜ[ℚ] changeOfVariables.1 (v ⊗ₜ[ℚ] w)) := by
  simp only [mul_tmul]
  ext <;> simp <;> ring

/-- Property: `a / 2` and `-b / 2` are idempotents of the perturbed multiplication with sum `1`,
so the perturbed algebra splits as `ℚ × ℚ` along the basis `a`, `b`. -/
theorem half_a_sub_half_b :
    (1 / 2 : ℚ) • changeOfVariables.2.2 0 - (1 / 2 : ℚ) • changeOfVariables.2.2 1 = 1 := by
  rw [basis_zero, basis_one]
  ext <;> simp
  norm_num

/-- Example (two factors, sum): `a ⊗ b + b ⊗ a = 2 (x ⊗ x) - 2 (1 ⊗ 1)`; each term has an even
number of factors `1`. -/
theorem a_tmul_b_add :
    changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1 +
      changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 0 =
    (2 : ℚ) • ((ε : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε])) - (2 : ℚ) • ((1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε])) := by
  rw [basis_zero, basis_one]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, two_smul]
  abel

/-- Example (two factors, difference): `a ⊗ b - b ⊗ a = 2 (1 ⊗ x) - 2 (x ⊗ 1)`; each term has an
odd number of factors `1`. -/
theorem a_tmul_b_sub :
    changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1 -
      changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 0 =
    (2 : ℚ) • ((1 : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε])) - (2 : ℚ) • ((ε : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε])) := by
  rw [basis_zero, basis_one]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, two_smul]
  abel

/-- Example (three factors, sum): `a ⊗ a ⊗ b + b ⊗ b ⊗ a` is
`2 (x ⊗ x ⊗ x) - 2 (x ⊗ 1 ⊗ 1) - 2 (1 ⊗ x ⊗ 1) + 2 (1 ⊗ 1 ⊗ x)`; each term has an even number
of factors `1`. -/
theorem a_tmul_a_tmul_b_add :
    changeOfVariables.2.2 0 ⊗ₜ[ℚ] (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1) +
      changeOfVariables.2.2 1 ⊗ₜ[ℚ] (changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 0) =
    (2 : ℚ) • ((ε : ℚ[ε]) ⊗ₜ[ℚ] ((ε : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]))) -
      (2 : ℚ) • ((ε : ℚ[ε]) ⊗ₜ[ℚ] ((1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]))) -
      (2 : ℚ) • ((1 : ℚ[ε]) ⊗ₜ[ℚ] ((ε : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]))) +
      (2 : ℚ) • ((1 : ℚ[ε]) ⊗ₜ[ℚ] ((1 : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]))) := by
  rw [basis_zero, basis_one]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, two_smul]
  abel

/-- Example (three factors, difference): `a ⊗ a ⊗ b - b ⊗ b ⊗ a` is
`2 (x ⊗ 1 ⊗ x) + 2 (1 ⊗ x ⊗ x) - 2 (x ⊗ x ⊗ 1) - 2 (1 ⊗ 1 ⊗ 1)`; each term has an odd number of
factors `1`. -/
theorem a_tmul_a_tmul_b_sub :
    changeOfVariables.2.2 0 ⊗ₜ[ℚ] (changeOfVariables.2.2 0 ⊗ₜ[ℚ] changeOfVariables.2.2 1) -
      changeOfVariables.2.2 1 ⊗ₜ[ℚ] (changeOfVariables.2.2 1 ⊗ₜ[ℚ] changeOfVariables.2.2 0) =
    (2 : ℚ) • ((ε : ℚ[ε]) ⊗ₜ[ℚ] ((1 : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]))) +
      (2 : ℚ) • ((1 : ℚ[ε]) ⊗ₜ[ℚ] ((ε : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]))) -
      (2 : ℚ) • ((ε : ℚ[ε]) ⊗ₜ[ℚ] ((ε : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]))) -
      (2 : ℚ) • ((1 : ℚ[ε]) ⊗ₜ[ℚ] ((1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]))) := by
  rw [basis_zero, basis_one]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, two_smul]
  abel

/-- The product over `n` places of the factors `c i + x` is the sum, over the sets `U`
of places, of the product of the `c i` for `i` in `U` times the monomial with `1` at the places
of `U` and `x` at the other places. -/
theorem tprod_smul_one_add_eps (n : ℕ) (c : Fin n → ℚ) :
    PiTensorProduct.tprod ℚ (fun i => c i • (1 : ℚ[ε]) + ε) =
      ∑ U : Finset (Fin n), (∏ i ∈ U, c i) •
        PiTensorProduct.tprod ℚ (U.piecewise (fun _ => (1 : ℚ[ε])) fun _ => ε) := by
  have h := (PiTensorProduct.tprod ℚ (s := fun _ : Fin n => ℚ[ε])).map_add_univ
    (fun i => c i • (1 : ℚ[ε])) (fun _ => ε)
  rw [show (fun i => c i • (1 : ℚ[ε]) + ε) = (fun i => c i • (1 : ℚ[ε])) + fun _ => ε from rfl, h]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← MultilinearMap.map_piecewise_smul]
  congr 1
  funext i
  by_cases hi : i ∈ U <;> simp [Finset.piecewise, hi]

/-- The family with `a = x + 1` at the places of `S` and `b = x - 1` at the other
places. -/
theorem piecewise_basis_zero_one (n : ℕ) (S : Finset (Fin n)) :
    (S.piecewise (fun _ => changeOfVariables.2.2 0) fun _ => changeOfVariables.2.2 1) =
      fun i => (if i ∈ S then (1 : ℚ) else -1) • (1 : ℚ[ε]) + ε := by
  funext i
  by_cases hi : i ∈ S
  · simp [Finset.piecewise, hi, basis_zero, add_comm]
  · simp [Finset.piecewise, hi, basis_one, sub_eq_add_neg, add_comm]

/-- The family with `b = x - 1` at the places of `S` and `a = x + 1` at the other
places. -/
theorem piecewise_basis_one_zero (n : ℕ) (S : Finset (Fin n)) :
    (S.piecewise (fun _ => changeOfVariables.2.2 1) fun _ => changeOfVariables.2.2 0) =
      fun i => (-if i ∈ S then (1 : ℚ) else -1) • (1 : ℚ[ε]) + ε := by
  funext i
  by_cases hi : i ∈ S
  · simp [Finset.piecewise, hi, basis_one, sub_eq_add_neg, add_comm]
  · simp [Finset.piecewise, hi, basis_zero, add_comm]

/-- Example (`n` factors, sum): for a set `S` of places, the monomial with `a` at the places of
`S` and `b` at the other places, plus its swap with `b` at the places of `S` and `a` at the other
places, is a combination of the monomials in `1` and `x` with an even number of factors `1`. -/
theorem tprod_add_swap_mem_span (n : ℕ) (S : Finset (Fin n)) :
    PiTensorProduct.tprod ℚ
        (S.piecewise (fun _ => changeOfVariables.2.2 0) fun _ => changeOfVariables.2.2 1) +
      PiTensorProduct.tprod ℚ
        (S.piecewise (fun _ => changeOfVariables.2.2 1) fun _ => changeOfVariables.2.2 0) ∈
    Submodule.span ℚ {t | ∃ U : Finset (Fin n), Even U.card ∧
      t = PiTensorProduct.tprod ℚ (U.piecewise (fun _ => (1 : ℚ[ε])) fun _ => ε)} := by
  rw [piecewise_basis_zero_one, piecewise_basis_one_zero, tprod_smul_one_add_eps,
    tprod_smul_one_add_eps, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun U _ => ?_
  rw [← add_smul, Finset.prod_neg]
  rcases Nat.even_or_odd U.card with hU | hU
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, hU, rfl⟩)
  · rw [hU.neg_one_pow, neg_one_mul, add_neg_cancel, zero_smul]
    exact Submodule.zero_mem _

/-- Example (`n` factors, difference): the same monomial minus its swap is a combination of the
monomials in `1` and `x` with an odd number of factors `1`. -/
theorem tprod_sub_swap_mem_span (n : ℕ) (S : Finset (Fin n)) :
    PiTensorProduct.tprod ℚ
        (S.piecewise (fun _ => changeOfVariables.2.2 0) fun _ => changeOfVariables.2.2 1) -
      PiTensorProduct.tprod ℚ
        (S.piecewise (fun _ => changeOfVariables.2.2 1) fun _ => changeOfVariables.2.2 0) ∈
    Submodule.span ℚ {t | ∃ U : Finset (Fin n), Odd U.card ∧
      t = PiTensorProduct.tprod ℚ (U.piecewise (fun _ => (1 : ℚ[ε])) fun _ => ε)} := by
  rw [piecewise_basis_zero_one, piecewise_basis_one_zero, tprod_smul_one_add_eps,
    tprod_smul_one_add_eps, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun U _ => ?_
  rw [Finset.prod_neg]
  rcases Nat.even_or_odd U.card with hU | hU
  · rw [hU.neg_one_pow, one_mul, sub_self]
    exact Submodule.zero_mem _
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, hU, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, hU, rfl⟩))

end LeeVariablesSanity
