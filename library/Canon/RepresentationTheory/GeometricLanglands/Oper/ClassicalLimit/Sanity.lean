import Canon.RepresentationTheory.GeometricLanglands.Oper.ClassicalLimit
import Mathlib.Algebra.Polynomial.Roots

universe u

open scoped TensorProduct PowerSeries
open LieAlgebra.FormalLoopAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.ClassicalLimitSanity

section Zcl

/-- The mode `J^X_n` of `a tᵐ ⊗ ξ` is `ξ(X) a` when `n + m = -1`, and `0` otherwise.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem modeFunctional_single_tmul {k L : Type*} [Field k] [AddCommGroup L] [Module k L] (X : L)
    (n m : ℤ) (a : k) (ξ : Module.Dual k L) :
    modeFunctional k X n (HahnSeries.single m a ⊗ₜ ξ) = if n + m = -1 then ξ X * a else 0 := by
  simp only [modeFunctional, dualPairing, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.flip_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, dualTensorHom_apply,
    LinearMap.mulLeft_apply, mul_smul_comm, HahnSeries.single_mul_single, one_mul,
    LaurentSeries.residue, HahnSeries.coeff.linearMap_apply]
  split_ifs with h
  · simp [h]
  · simp [HahnSeries.coeff_single_of_ne (Ne.symm h)]

/-- `p(c a) = Q(c)` for `Q = p(a X)`, `p` a polynomial in several variables.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem eval_aeval_C_mul_X {σ : Type*} (a : σ → ℚ) (p : MvPolynomial σ ℚ) (c : ℚ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X) p).eval c =
      MvPolynomial.eval (fun i => c * a i) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hp, MvPolynomial.eval_X]
    ring

/-- Degenerate case (abelian `𝔤`): the coadjoint action is trivial, so every polynomial function
on `𝔤* ⊗ ω_K` lies in `Z^cl`. Fails for an invariance test reading off the constant term instead
of the linear term, and for any action not factoring through `ad`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem mem_invariantPolynomialFunctions_iff_of_isLieAbelian {k g : Type*} [Field k] [Infinite k]
    [LieRing g] [LieAlgebra k g] [IsLieAbelian g] (F : LaurentSeries k ⊗[k] Module.Dual k g → k) :
    F ∈ invariantPolynomialFunctions k g ↔ IsPolynomialFunction F := by
  have h0 : ∀ x φ, coadjointAction k g x φ = 0 := by
    intro x φ
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul f X =>
      have hX : (LieAlgebra.ad k g X : Module.End k g) = 0 := LinearMap.ext fun Y => by
        simpa using trivial_lie_zero g g X Y
      simp [coadjointAction, hX, TensorProduct.map_zero_right]
  exact ⟨fun h => h.1, fun h => ⟨h, fun x φ => ⟨Polynomial.C (F φ), fun ε => by simp [h0],
    by simp⟩⟩⟩

/-- `x = E₀₀ ∈ 𝔤𝔩₂ ⊗ K` (a constant loop).
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
noncomputable def loopE₀₀ : LaurentSeries ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  HahnSeries.single (0 : ℤ) (1 : ℚ) ⊗ₜ Matrix.single 0 0 1

/-- The point `t⁻¹ ⊗ E₀₁*` of `𝔤𝔩₂* ⊗ ω_K`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
noncomputable def pointE₀₁ : LaurentSeries ℚ ⊗[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ Matrix.entryLinearMap ℚ ℚ 0 1

/-- Test (sign of the coadjoint action): `⟨x·φ, y⟩ = -⟨φ, [x, y]⟩`; for `x = E₀₀`,
`φ = t⁻¹ ⊗ E₀₁*`, `y = E₀₁` the mode `J^{E₀₁}_0(x·φ)` is `-E₀₁*([E₀₀, E₀₁]) = -1`. Fails for
`ξ ∘ ad X` in place of `-ξ ∘ ad X` (value `1`) and for a trivial action (value `0`).
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem modeFunctional_coadjointAction :
    modeFunctional ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) 0
      (coadjointAction ℚ _ loopE₀₀ pointE₀₁) = -1 := by
  simp [loopE₀₀, pointE₀₁, coadjointAction, modeFunctional_single_tmul,
    Module.Dual.transpose_apply, Ring.lie_def]

/-- `J^{E₀₁}_0(t⁻¹ ⊗ E₀₁*) = 1`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem modeFunctional_pointE₀₁ :
    modeFunctional ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) 0 pointE₀₁ = 1 := by
  simp [pointE₀₁, modeFunctional_single_tmul]

/-- Non-instance: for `𝔤 = 𝔤𝔩₂(ℚ)` the mode `J^{E₀₁}_0` (a linear coordinate) is not in `Z^cl`:
along `x = E₀₀` at `φ = t⁻¹ ⊗ E₀₁*` its derivative is `-1`. Fails for `Z^cl` taken to be all
polynomial functions, and for a trivial action.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem modeFunctional_not_mem :
    ⇑(modeFunctional ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) 0) ∉
      invariantPolynomialFunctions ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  obtain ⟨q, hq, hq1⟩ := h.2 loopE₀₀ pointE₀₁
  have hq' : q = Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X :=
    Polynomial.funext fun ε => by
      rw [hq, map_add, map_smul, modeFunctional_coadjointAction, modeFunctional_pointE₀₁]
      simp
  rw [hq'] at hq1
  simp [Polynomial.coeff_one] at hq1

/-- Non-instance: `(J^{E₀₁}_0)²` is not in `Z^cl` for `𝔤𝔩₂(ℚ)`: along `x = E₀₀` at
`φ = t⁻¹ ⊗ E₀₁*` it is `(1 - ε)²`, with linear term `-2`. Fails for the derivative taken at the
origin instead of at `φ` (`ε ↦ F(ε x·φ)` has no linear term for a quadratic `F`), and for `Z^cl`
taken to be all polynomial functions.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem modeFunctional_sq_not_mem :
    (fun φ => modeFunctional ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) 0 φ ^ 2) ∉
      invariantPolynomialFunctions ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  obtain ⟨q, hq, hq1⟩ := h.2 loopE₀₀ pointE₀₁
  have hq' : q = Polynomial.C 1 + Polynomial.C (-2) * Polynomial.X + Polynomial.X ^ 2 :=
    Polynomial.funext fun ε => by
      rw [hq]
      show modeFunctional _ _ _ (pointE₀₁ + ε • _) ^ 2 = _
      rw [map_add, map_smul, modeFunctional_coadjointAction, modeFunctional_pointE₀₁]
      simp only [smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
  rw [hq'] at hq1
  simp [Polynomial.coeff_one] at hq1

/-- Agreement: for `𝔤 = ℚ` the mode `J_{-1}(φ) = Res φ(t) t⁻¹ dt` (the coefficient of `t⁰`) lies in
`Z^cl`: a coordinate of `𝔤* ⊗ ω_K` with negative index is a polynomial function. Fails for modes
indexed by `ℕ` (functions on `𝔤* ⊗ ω_K / 𝔤* ⊗ ω_O`-type coordinates only).
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem modeFunctional_neg_one_mem :
    ⇑(modeFunctional ℚ (1 : ℚ) (-1)) ∈ invariantPolynomialFunctions ℚ ℚ := by
  have : IsLieAbelian ℚ := ⟨fun a b => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  exact (mem_invariantPolynomialFunctions_iff_of_isLieAbelian _).2
    fun _ => ⟨MvPolynomial.X (1, -1), fun φ _ => by simp⟩

/-- The point `t⁻¹ ⊗ id` of `ℚ* ⊗ ω_K`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
noncomputable def pointT : LaurentSeries ℚ ⊗[ℚ] Module.Dual ℚ ℚ :=
  HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ LinearMap.id

/-- Non-instance: for `𝔤 = ℚ` the indicator of the hyperplane `{J_0 = 0}` is not in `Z^cl`: it is
invariant (the action is trivial) but on the line `c t⁻¹` it is `δ_{c,0}`, not a polynomial.
Fails for `Z^cl` taken to be all invariant functions.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem hyperplaneIndicator_not_mem :
    (fun φ => if modeFunctional ℚ (1 : ℚ) 0 φ = 0 then (1 : ℚ) else 0) ∉
      invariantPolynomialFunctions ℚ ℚ := by
  intro h
  obtain ⟨p, hp⟩ := h.1 1
  have hmem (c : ℚ) (X : ℚ) (n : ℤ) (hn : 1 ≤ n) : modeFunctional ℚ X n (c • pointT) = 0 := by
    simp only [map_smul, pointT, modeFunctional_single_tmul]
    rw [if_neg (by omega), smul_zero]
  set Q := MvPolynomial.aeval (fun i : ℚ × ℤ =>
    Polynomial.C (modeFunctional ℚ i.1 i.2 pointT) * Polynomial.X) p with hQdef
  have hQ (c : ℚ) : Q.eval c = if c = 0 then 1 else 0 := by
    have e := hp (c • pointT) (hmem c)
    have hJ : modeFunctional ℚ (1 : ℚ) 0 (c • pointT) = c := by
      simp [pointT, modeFunctional_single_tmul]
    simp only [hJ] at e
    simp only [map_smul, smul_eq_mul] at e
    rw [hQdef, eval_aeval_C_mul_X, ← e]
  have h0 : Q * Polynomial.X = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_mul, hQ, Polynomial.eval_X, Polynomial.eval_zero]
      split_ifs with hc <;> simp [hc]
  have e0 := hQ 0
  rw [(mul_eq_zero.1 h0).resolve_right Polynomial.X_ne_zero] at e0
  simp at e0

/-- Instance (non-abelian `𝔤`): for `𝔤𝔩₂(ℚ)` the central mode `J^I_n` lies in `Z^cl`, since
`⟨x·φ, I⟩ = -⟨φ, [x, I]⟩ = 0`. Fails for an invariance test that rejects non-constant functions
for non-abelian `𝔤`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem centralMode_mem (n : ℤ) :
    ⇑(modeFunctional ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ) n) ∈
      invariantPolynomialFunctions ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  have h0 : ∀ x φ, modeFunctional ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ) n
      (coadjointAction ℚ _ x φ) = 0 := by
    intro x φ
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul f X =>
      induction φ using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul h ξ =>
        simp [coadjointAction, modeFunctional, dualPairing, Module.Dual.transpose_apply,
          Ring.lie_def]
  refine ⟨fun _ => ⟨MvPolynomial.X (1, n), fun φ _ => by simp⟩, fun x φ => ?_⟩
  exact ⟨Polynomial.C (modeFunctional ℚ 1 n φ), fun ε => by simp [h0], by simp⟩

/-- `⟨(f ⊗ X)·φ, Y⟩ = -f ⟨φ, [X, Y]⟩` for every `φ ∈ 𝔤* ⊗ ω_K`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem dualPairing_coadjointAction_tmul {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    (f : LaurentSeries k) (X : g) (φ : LaurentSeries k ⊗[k] Module.Dual k g) (Y : g) :
    dualPairing k (coadjointAction k g (f ⊗ₜ X) φ) Y = -(f * dualPairing k φ ⁅X, Y⁆) := by
  induction φ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring
  | tmul h ξ => simp [coadjointAction, dualPairing, Module.Dual.transpose_apply]

/-- The coefficient of `tᵘ` in `⟨φ(t), X⟩` is the mode `J^X_{-u-1}(φ)`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem coeff_dualPairing {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    (φ : LaurentSeries k ⊗[k] Module.Dual k L) (X : L) (u : ℤ) :
    (dualPairing k φ X).coeff u = modeFunctional k X (-u - 1) φ := by
  have h : modeFunctional k X (-u - 1) φ =
      (HahnSeries.single (-u - 1) (1 : k) * dualPairing k φ X).coeff (-1) := rfl
  rw [h, HahnSeries.coeff_single_mul, one_mul]
  congr 1; ring

/-- For Laurent series vanishing below `t^{-N}`, the coefficient of `tᵐ` in a product is a
finite sum over `-N ≤ u ≤ m + N`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem coeff_mul_eq_sum_Icc {R : Type*} [CommRing R] (a b : LaurentSeries R) (N m : ℤ)
    (ha : ∀ u < -N, a.coeff u = 0) (hb : ∀ v < -N, b.coeff v = 0) :
    (a * b).coeff m = ∑ u ∈ Finset.Icc (-N) (m + N), a.coeff u * b.coeff (m - u) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij -
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨hi, hj, rfl⟩ := hij
    have hi' : -N ≤ i := not_lt.1 fun h => hi (ha i h)
    have hj' : -N ≤ j := not_lt.1 fun h => hj (hb j h)
    simp only [Finset.mem_Icc]; omega
  · rintro ⟨i, j⟩ hij - ⟨i', j'⟩ hij' - (rfl : i = i')
    rw [Finset.mem_antidiagonal] at hij hij'
    simp only [Prod.mk.injEq, true_and]; omega
  · intro u _ hu
    refine ⟨(u, m - u), ?_, ?_, rfl⟩
    · rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul hu, right_ne_zero_of_mul hu, by ring⟩
    · simpa using hu
  · rintro ⟨i, j⟩ hij -
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨-, -, rfl⟩ := hij
    simp

/-- The trace form `Σᵢⱼ Eᵢⱼ Eⱼᵢ ∈ (Sym 𝔤𝔩₂)^{𝔤𝔩₂}`, `ξ ↦ tr(ξ²)` on `𝔤𝔩₂* ≅ 𝔤𝔩₂`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
noncomputable def traceFormSym : SymmetricAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ∑ i, ∑ j, SymmetricAlgebra.ι ℚ _ (Matrix.single i j 1) *
    SymmetricAlgebra.ι ℚ _ (Matrix.single j i 1)

/-- `⟨φ, Y⟩ = Σᵢⱼ Yᵢⱼ ⟨φ, Eᵢⱼ⟩`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem dualPairing_eq_sum (φ : LaurentSeries ℚ ⊗[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Y : Matrix (Fin 2) (Fin 2) ℚ) :
    dualPairing ℚ φ Y = ∑ i, ∑ j, Y i j • dualPairing ℚ φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- `P(φ(t)) = Σᵢⱼ ⟨φ, Eᵢⱼ⟩ ⟨φ, Eⱼᵢ⟩ = tr(φ(t)²)` for the trace form `P`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem polynomialSeries_traceFormSym
    (φ : LaurentSeries ℚ ⊗[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    polynomialSeries ℚ traceFormSym φ = ∑ i, ∑ j,
      dualPairing ℚ φ (Matrix.single i j 1) * dualPairing ℚ φ (Matrix.single j i 1) := by
  simp only [polynomialSeries, traceFormSym, map_sum, map_mul, SymmetricAlgebra.lift_ι_apply]

/-- Helper (invariance of the trace form): `tr(φ (x·φ)) + tr((x·φ) φ) = 0`, the derivative of
`tr(φ(t)²)` along the coadjoint vector field of `x`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem traceForm_cross (x : LaurentSeries ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (φ : LaurentSeries ℚ ⊗[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    ∑ i, ∑ j, (dualPairing ℚ φ (Matrix.single i j 1) *
        dualPairing ℚ (coadjointAction ℚ _ x φ) (Matrix.single j i 1) +
      dualPairing ℚ (coadjointAction ℚ _ x φ) (Matrix.single i j 1) *
        dualPairing ℚ φ (Matrix.single j i 1)) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))
    simp only [map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  | tmul f X =>
    have hb (i j : Fin 2) : dualPairing ℚ φ ⁅X, Matrix.single i j 1⁆ =
        ∑ k, ∑ l, ⁅X, Matrix.single i j (1 : ℚ)⁆ k l • dualPairing ℚ φ (Matrix.single k l 1) :=
      dualPairing_eq_sum φ _
    simp only [dualPairing_coadjointAction_tmul, hb, Fin.sum_univ_two]
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
      Fin.sum_univ_two, Algebra.smul_def]
    simp [map_sub, map_neg]
    ring

/-- `P_n(φ) = Res P(φ(t)) tⁿ dt` is the coefficient of `t^{-1-n}` in `P(φ(t))`.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem polynomialMode_traceFormSym_eq (n : ℤ)
    (φ : LaurentSeries ℚ ⊗[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    polynomialMode ℚ traceFormSym n φ = (polynomialSeries ℚ traceFormSym φ).coeff (-1 - n) := by
  show (HahnSeries.single n (1 : ℚ) * _).coeff (-1) = _
  rw [HahnSeries.coeff_single_mul, one_mul]

/-- Test (the source's example, BD 2.9.8, degree 2): for `𝔤 = 𝔤𝔩₂(ℚ)` and the trace form
`P = tr(ξ²) ∈ (Sym 𝔤)^𝔤`, `φ ↦ Res tr(φ(t)²) tⁿ dt` lies in `Z^cl`. Along `x·φ` it is
`F(φ) + ε² F(x·φ)`, so it fails for an invariance test also forbidding the quadratic term, or
requiring `F(x·φ) = F(0)`, and for polynomiality in a bounded set of modes.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
theorem polynomialMode_traceFormSym_mem (n : ℤ) :
    polynomialMode ℚ traceFormSym n ∈
      invariantPolynomialFunctions ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun N => ?_, fun x φ => ?_⟩
  · refine ⟨∑ i, ∑ j, ∑ u ∈ Finset.Icc (-N) (-1 - n + N),
      MvPolynomial.X (Matrix.single i j 1, -u - 1) *
        MvPolynomial.X (Matrix.single j i 1, -(-1 - n - u) - 1), fun φ hφ => ?_⟩
    have hz (i j : Fin 2) (u : ℤ) (hu : u < -N) :
        (dualPairing ℚ φ (Matrix.single i j 1)).coeff u = 0 := by
      rw [coeff_dualPairing]; exact hφ _ _ (by omega)
    rw [polynomialMode_traceFormSym_eq, polynomialSeries_traceFormSym]
    simp only [HahnSeries.coeff_sum, map_sum, map_mul, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul_eq_sum_Icc _ _ N _ (hz i j) (hz j i)]
    simp only [coeff_dualPairing]
  · set ψ := coadjointAction ℚ (Matrix (Fin 2) (Fin 2) ℚ) x φ
    have key (ε : ℚ) : polynomialSeries ℚ traceFormSym (φ + ε • ψ) =
        polynomialSeries ℚ traceFormSym φ + (ε ^ 2) • polynomialSeries ℚ traceFormSym ψ := by
      have hc := traceForm_cross x φ
      simp only [polynomialSeries_traceFormSym, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, Algebra.smul_def, map_pow, Fin.sum_univ_two] at hc ⊢
      linear_combination (algebraMap ℚ (LaurentSeries ℚ) ε) * hc
    refine ⟨Polynomial.C (polynomialMode ℚ traceFormSym n φ) +
      Polynomial.C (polynomialMode ℚ traceFormSym n ψ) * Polynomial.X ^ 2, fun ε => ?_, ?_⟩
    · rw [polynomialMode_traceFormSym_eq, polynomialMode_traceFormSym_eq,
        polynomialMode_traceFormSym_eq, key]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, HahnSeries.coeff_add, HahnSeries.coeff_smul,
        smul_eq_mul]
      ring
    · simp [Polynomial.coeff_X_pow]

end Zcl

section zcl

variable {k : Type u} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The jet coefficients are the generators `x_{r,n}`.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem coeff_jetSeries {S : Type*} [CommRing S] [Algebra k S] (r : S) (n : ℕ) :
    PowerSeries.coeff n (Algebra.jetSeries k S r) =
      Ideal.Quotient.mk (Algebra.jetRelations k S) (MvPolynomial.X (r, n)) := by
  show PowerSeries.coeff n (PowerSeries.map (Ideal.Quotient.mk (Algebra.jetRelations k S))
    (Algebra.genericJet k S r)) = _
  simp [Algebra.genericJet, PowerSeries.coeff_map]

/-- The `Der O`-action on a generator `x_{r,n}`.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem derivation_mk_X {S : Type*} [CommRing S] [Algebra k S] (A : Derivation k S S)
    (ξ : Derivation k k⟦X⟧ k⟦X⟧) (r : S) (n : ℕ) :
    Algebra.JetAlgebra.derivation A ξ
        (Ideal.Quotient.mk (Algebra.jetRelations k S) (MvPolynomial.X (r, n))) =
      Ideal.Quotient.mk (Algebra.jetRelations k S) (PowerSeries.coeff n
        (PowerSeries.map (MvPolynomial.C : k →+* MvPolynomial (S × ℕ) k)
            (PowerSeries.derivative k (ξ PowerSeries.X)) * Algebra.genericJet k S (A r) -
          PowerSeries.map (MvPolynomial.C : k →+* MvPolynomial (S × ℕ) k) (ξ PowerSeries.X) *
            PowerSeries.derivative _ (Algebra.genericJet k S r))) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k]
  simp only [Algebra.JetAlgebra.derivation, Derivation.liftOfRightInverse_apply,
    MvPolynomial.mkDerivation_X]

/-- Characterisation: `∇` extends `∂`, `∇(r ⊗ 1) = ∂r ⊗ 1` (the connection lies over the vector
field of the chart; the field `conn_algebraMap` of `classicalHitchinDAlgebra`). Fails for a
connection acting on the fibre `z^cl_𝔤(O)` only.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem classicalHitchinConnection_tmul_one (c : AlgebraicGeometry.CurveCoordinate k R) (r : R) :
    classicalHitchinConnection k g c (r ⊗ₜ 1) = c.deriv r ⊗ₜ 1 := by
  simp [classicalHitchinConnection, Derivation.tensorProduct]

/-- `ρ(L₋₁) x_{P,n} = (n + 1) x_{P,n+1}` on `z^cl_𝔤(O)`.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem classicalFeiginFrenkelDerivation_coeff (P : symInvariants k g) (n : ℕ) :
    classicalFeiginFrenkelDerivation k g (-PowerSeries.derivative k)
        (PowerSeries.coeff n (Algebra.jetSeries k _ P)) =
      ((n + 1 : ℕ) : k) • PowerSeries.coeff (n + 1) (Algebra.jetSeries k _ P) := by
  rw [coeff_jetSeries, coeff_jetSeries, classicalFeiginFrenkelDerivation, derivation_mk_X]
  simp [Algebra.genericJet, PowerSeries.coeff_derivative, mul_comm]
  rw [← Nat.cast_succ, ← Nat.cast_succ, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Test (horizontal Taylor jet, all orders): `∇(1 ⊗ x_{P,n}) = (n + 1)(1 ⊗ x_{P,n+1})`, i.e.
`∇ Σ x_{P,n} tⁿ = 0` with `∇ t = -1` on the jet variable. Fails for `ρ(∂_t)` in place of
`ρ(L₋₁)`, for a connection without the fibre term, and for a fibre term of the wrong order.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem classicalHitchinConnection_one_tmul_coeff (c : AlgebraicGeometry.CurveCoordinate k R)
    (P : symInvariants k g) (n : ℕ) :
    classicalHitchinConnection k g c (1 ⊗ₜ PowerSeries.coeff n (Algebra.jetSeries k _ P)) =
      ((n + 1 : ℕ) : k) • (1 ⊗ₜ PowerSeries.coeff (n + 1) (Algebra.jetSeries k _ P)) := by
  simp [classicalHitchinConnection, Derivation.tensorProduct,
    classicalFeiginFrenkelDerivation_coeff]

/-- Test (horizontal Taylor jet): `∇(1 ⊗ x_{P,0}) = 1 ⊗ x_{P,1}`, i.e. `∇ P(t) = ∂_t P(t)` on
`Σ x_{P,n} tⁿ`, as for `J(C_{ω_X})` with `Spec z^cl = Hitch`. Fails for `ρ(∂_t)` in place of
`ρ(L₋₁) = ρ(-∂_t)` (value `-x_{P,1}`) and for a connection without the fibre term (value `0`).
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem classicalHitchinConnection_one_tmul_coeff_zero (c : AlgebraicGeometry.CurveCoordinate k R)
    (P : symInvariants k g) :
    classicalHitchinConnection k g c (1 ⊗ₜ PowerSeries.coeff 0 (Algebra.jetSeries k _ P)) =
      1 ⊗ₜ PowerSeries.coeff 1 (Algebra.jetSeries k _ P) := by
  simpa using classicalHitchinConnection_one_tmul_coeff c P 0

/-- For `𝔤 = 0` (`(Sym 𝔤)^𝔤 = k`) the `Der O`-action `ρ(L₋₁)` on `z^cl_𝔤(O) = J(k)` is zero.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem classicalFeiginFrenkelDerivation_eq_zero [Subsingleton g] :
    classicalFeiginFrenkelDerivation k g (-PowerSeries.derivative k) = 0 := by
  have hP (P : symInvariants k g) : ∃ a : k, P = algebraMap k _ a := by
    have h (x : SymmetricAlgebra k g) : ∃ a : k, x = algebraMap k _ a := by
      induction x using SymmetricAlgebra.induction with
      | algebraMap a => exact ⟨a, rfl⟩
      | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      | mul a b ha hb =>
        obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a * b, (map_mul _ _ _).symm⟩
      | add a b ha hb =>
        obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a + b, (map_add _ _ _).symm⟩
    obtain ⟨a, ha⟩ := h P.1
    exact ⟨a, Subtype.ext ha⟩
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk _ (MvPolynomial.C a) = algebraMap k _ a from rfl,
      Derivation.map_algebraMap, Derivation.zero_apply]
  | add p q hp hq =>
    simp only [Derivation.zero_apply] at hp hq ⊢
    rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    obtain ⟨P, n⟩ := i
    obtain ⟨a, rfl⟩ := hP P
    have hX := classicalFeiginFrenkelDerivation_coeff (k := k) (g := g) (algebraMap k _ a) n
    rw [coeff_jetSeries, AlgHom.commutes, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C, if_neg n.succ_ne_zero, smul_zero] at hX
    simp only [Derivation.zero_apply] at hp ⊢
    rw [map_mul, Derivation.leibniz, hX, hp, smul_zero, smul_zero, add_zero]

/-- Degenerate case (`𝔤 = 0`): `z^cl|_U` is the constant `D_U`-algebra `O_U ⊗ J(k)`, its
connection being that of `DAlgebra.twist` for the zero `Der O`-action, `∇ = ∂ ⊗ 1`. Fails for a
fibre term not factoring through `(Sym 𝔤)^𝔤` (e.g. `∂_t` on a jet variable of `k` itself).
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
theorem classicalHitchinDAlgebra_conn_of_subsingleton {k g R : Type u} [CommRing k] [LieRing g]
    [LieAlgebra k g] [Subsingleton g] [CommRing R] [Algebra k R]
    (c : AlgebraicGeometry.CurveCoordinate k R) :
    (classicalHitchinDAlgebra k g c).conn =
      (AlgebraicGeometry.DAlgebra.twist c (ClassicalFeiginFrenkelAlgebra k g) 0).conn := by
  ext x
  simp [classicalHitchinDAlgebra, classicalHitchinConnection, Derivation.tensorProduct,
    AlgebraicGeometry.DAlgebra.twist, classicalFeiginFrenkelDerivation_eq_zero]

end zcl

end LieAlgebra.ClassicalLimitSanity
