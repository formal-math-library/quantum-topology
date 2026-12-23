import Canon.Algebra.Vertex.OperatorAlgebra.Basic
import Canon.Algebra.Vertex.OperatorAlgebra.Basic.Sanity
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial VertexOperator

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.OperatorAlgebra.Basic

/-- The Fock space `M(1) = ℂ[x₀, x₁, …]` of the rank-one Heisenberg algebra, `x_k ↔ α_{-k-1}1`. -/
abbrev HeisenbergFock : Type := MvPolynomial ℕ ℂ

/-- The Heisenberg modes on `M(1)`: `α_{-k} = x_{k-1} ·` and `α_k = k ∂/∂x_{k-1}` for `k > 0`,
`α_0 = 0` (zero momentum). -/
def heisenbergMode (n : ℤ) : Module.End ℂ HeisenbergFock :=
  if n < 0 then LinearMap.mulLeft ℂ (X (-n - 1).toNat)
  else (n : ℂ) • (pderiv (n - 1).toNat).toLinearMap

theorem heisenbergMode_of_neg {n : ℤ} (hn : n < 0) (p : HeisenbergFock) :
    heisenbergMode n p = X (-n - 1).toNat * p := by
  rw [heisenbergMode, if_pos hn]
  rfl

theorem heisenbergMode_of_nonneg {n : ℤ} (hn : 0 ≤ n) (p : HeisenbergFock) :
    heisenbergMode n p = (n : ℂ) • pderiv (n - 1).toNat p := by
  rw [heisenbergMode, if_neg (not_lt.2 hn)]
  rfl

/-- Partial derivatives commute. -/
theorem pderiv_pderiv_comm (i j : ℕ) (p : HeisenbergFock) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    classical
    simp only [pderiv_mul, map_add, pderiv_X, hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp; ring

/-- The Heisenberg relations `[α_m, α_n] = m δ_{m+n,0}`. -/
theorem heisenbergMode_commutator (m n : ℤ) :
    heisenbergMode m * heisenbergMode n - heisenbergMode n * heisenbergMode m =
      if m + n = 0 then (m : ℂ) • 1 else 0 := by
  classical
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  rcases lt_or_ge m 0 with hm | hm <;> rcases lt_or_ge n 0 with hn | hn
  · rw [if_neg (by omega)]
    simp only [heisenbergMode_of_neg hm, heisenbergMode_of_neg hn, LinearMap.zero_apply]
    ring
  · simp only [heisenbergMode_of_neg hm, heisenbergMode_of_nonneg hn, pderiv_mul, pderiv_X,
      Pi.single_apply, mul_smul_comm, smul_add]
    by_cases hmn : m + n = 0
    · rw [if_pos hmn, if_pos (by omega)]
      simp only [one_mul, LinearMap.smul_apply, Module.End.one_apply]
      rw [show (n : ℂ) = -(m : ℂ) by rw [show n = -m by omega]; push_cast; ring]
      abel_nf
      simp
    · rw [if_neg hmn]
      by_cases hn0 : n = 0
      · subst hn0
        simp
      · rw [if_neg (by omega)]
        simp
  · simp only [heisenbergMode_of_neg hn, heisenbergMode_of_nonneg hm, pderiv_mul, pderiv_X,
      Pi.single_apply, mul_smul_comm, smul_add]
    by_cases hmn : m + n = 0
    · rw [if_pos hmn, if_pos (by omega)]
      simp only [one_mul, LinearMap.smul_apply, Module.End.one_apply]
      abel_nf
    · rw [if_neg hmn]
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · rw [if_neg (by omega)]
        simp
  · rw [heisenbergMode_of_nonneg hn p, heisenbergMode_of_nonneg hm p,
      heisenbergMode_of_nonneg hm, heisenbergMode_of_nonneg hn, Derivation.map_smul,
      Derivation.map_smul, pderiv_pderiv_comm (m - 1).toNat,
      smul_comm (m : ℂ) (n : ℂ), sub_self]
    split_ifs with hmn
    · simp [show m = 0 by omega]
    · rfl

/-- `α_n p = 0` once `n - 1` exceeds every variable of `p`. -/
theorem heisenbergMode_eq_zero (p : HeisenbergFock) {n : ℤ}
    (hn : ((p.vars.sup id : ℕ) : ℤ) + 1 < n) : heisenbergMode n p = 0 := by
  rw [heisenbergMode_of_nonneg (by omega), pderiv_eq_zero_of_notMem_vars, smul_zero]
  intro h
  have := Finset.le_sup (f := id) h
  simp only [id] at this
  omega

theorem bddBelow_support_heisenbergMode (p : HeisenbergFock) :
    BddBelow (Function.support fun k : ℤ => heisenbergMode (-k - 1) p) :=
  ⟨-((p.vars.sup id : ℕ) : ℤ) - 2, fun k hk => by
    by_contra h
    exact hk (heisenbergMode_eq_zero p (by omega))⟩

/-- The Heisenberg field `α(z) = ∑ α_n z^{-n-1}` on `M(1)`. -/
def heisenbergField : VertexOperator ℂ HeisenbergFock :=
  VertexOperator.of_coeff (fun k => heisenbergMode (-k - 1)) bddBelow_support_heisenbergMode

theorem ncoeff_heisenbergField (n : ℤ) : ncoeff heisenbergField n = heisenbergMode n := by
  rw [heisenbergField, ncoeff_of_coeff]
  congr 1
  ring

/-- Vacuum property of the Heisenberg field: `α_n 1 = 0` for `n ≥ 0`. -/
theorem heisenbergMode_one_of_nonneg {n : ℤ} (hn : 0 ≤ n) : heisenbergMode n 1 = 0 := by
  rw [heisenbergMode_of_nonneg hn, pderiv_one, smul_zero]

/-- Creation: `α_{-1} 1 = x₀`, the weight-one generator of `M(1)`. -/
theorem heisenbergMode_neg_one_one : heisenbergMode (-1) 1 = X 0 := by
  rw [heisenbergMode_of_neg (by norm_num), mul_one]
  rfl

/-- Locality of the Heisenberg field: `(z - w)² [α(z), α(w)] = 0`, in modes. -/
theorem heisenbergField_locality (m n : ℤ) :
    ∑ i ∈ Finset.range (2 + 1), ((-1 : ℂ) ^ i * (Nat.choose 2 i : ℂ)) •
      (ncoeff heisenbergField (m + 2 - i) * ncoeff heisenbergField (n + i) -
        ncoeff heisenbergField (n + i) * ncoeff heisenbergField (m + 2 - i)) = 0 := by
  simp only [ncoeff_heisenbergField, heisenbergMode_commutator, Finset.sum_range_succ,
    Finset.sum_range_zero]
  by_cases h : m + n + 2 = 0
  · rw [if_pos (by push_cast; omega), if_pos (by push_cast; omega), if_pos (by push_cast; omega)]
    simp only [smul_smul]
    norm_num
    have e : ((m : ℂ) + 2) - 2 * ((m : ℂ) + 2 - 1) + m = 0 := by ring
    rw [← sub_eq_add_neg, ← sub_smul, ← add_smul, e, zero_smul]
  · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_neg (by push_cast; omega)]
    simp

/-- The conformal weight `wt(x^e) = ∑ (k + 1) e_k` of a monomial (`x_k` has weight `k + 1`). -/
def weight (e : ℕ →₀ ℕ) : ℕ := e.sum fun k n => (k + 1) * n

/-- The weight operator (the `L_0` of `M(1)`): `x^e ↦ wt(e) x^e`. -/
def weightOp : Module.End ℂ HeisenbergFock :=
  (basisMonomials ℕ ℂ).constr ℂ fun e => (weight e : ℂ) • monomial e 1

theorem coeff_weightOp (p : HeisenbergFock) (e : ℕ →₀ ℕ) :
    coeff e (weightOp p) = weight e * coeff e p := by
  refine MvPolynomial.induction_on' p (fun u a => ?_) (fun p q hp hq => ?_)
  · have hu : monomial u a = a • basisMonomials ℕ ℂ u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [hu, weightOp, map_smul, Module.Basis.constr_basis, coe_basisMonomials, coeff_smul,
      coeff_smul, coeff_smul]
    simp only [coeff_monomial]
    split_ifs with h
    · subst h
      simp only [smul_eq_mul, mul_one]
      ring
    · simp
  · rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

theorem mem_eigenspace_weightOp_iff (h : ℂ) (p : HeisenbergFock) :
    p ∈ weightOp.eigenspace h ↔ ∀ e ∈ p.support, (weight e : ℂ) = h := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hp e he
    have := congrArg (coeff e) hp
    rw [coeff_weightOp, coeff_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ (mem_support_iff.1 he) this
  · intro hp
    ext e
    rw [coeff_weightOp, coeff_smul, smul_eq_mul]
    by_cases he : e ∈ p.support
    · rw [hp e he]
    · rw [notMem_support_iff.1 he, mul_zero, mul_zero]

theorem finite_weight_eq (N : ℕ) : {e : ℕ →₀ ℕ | weight e = N}.Finite := by
  let g : ℕ →₀ ℕ := ∑ k ∈ Finset.range N, Finsupp.single k N
  refine (Set.finite_Iic g).subset fun e he => ?_
  have hle : ∀ k, (k + 1) * e k ≤ N := fun k => by
    by_cases hk : k ∈ e.support
    · rw [← show weight e = N from he]
      exact Finset.single_le_sum (f := fun k => (k + 1) * e k) (fun _ _ => Nat.zero_le _) hk
    · rw [Finsupp.notMem_support_iff.1 hk]
      simp
  intro k
  have hg : g k = if k < N then N else 0 := by
    simp [g, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hg]
  have := hle k
  split_ifs with hk
  · nlinarith
  · by_contra hne
    nlinarith

theorem weight_eq_of_natCast_eq {e : ℕ →₀ ℕ} {h : ℂ} (he : (weight e : ℂ) = h) :
    weight e = ⌊h.re⌋₊ := by
  rw [← he, Complex.natCast_re, Nat.floor_natCast]

/-- The weight spaces of `M(1)` are finite-dimensional. -/
theorem finiteDimensional_eigenspace_weightOp (h : ℂ) :
    FiniteDimensional ℂ (weightOp.eigenspace h) := by
  have hS : ((fun e => (monomial e 1 : HeisenbergFock)) ''
      {e : ℕ →₀ ℕ | weight e = ⌊h.re⌋₊}).Finite := (finite_weight_eq _).image _
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun e => (monomial e 1 : HeisenbergFock)) ''
      {e : ℕ →₀ ℕ | weight e = ⌊h.re⌋₊})) := FiniteDimensional.span_of_finite ℂ hS
  refine Submodule.finiteDimensional_of_le (S₁ := weightOp.eigenspace h)
    (S₂ := Submodule.span ℂ ((fun e => (monomial e 1 : HeisenbergFock)) ''
      {e : ℕ →₀ ℕ | weight e = ⌊h.re⌋₊})) (fun p hp => ?_)
  rw [mem_eigenspace_weightOp_iff] at hp
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [show monomial e (coeff e p) = coeff e p • (monomial e 1 : HeisenbergFock) by
    rw [smul_monomial, smul_eq_mul, mul_one] ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, weight_eq_of_natCast_eq (hp e he), rfl⟩)

/-- `M(1)` is the direct sum of its integral weight spaces. -/
theorem iSup_eigenspace_weightOp : ⨆ n : ℤ, weightOp.eigenspace (n : ℂ) = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun e _ => Submodule.mem_iSup_of_mem (weight e : ℤ) ?_
  rw [mem_eigenspace_weightOp_iff]
  intro e' he'
  rw [support_monomial] at he'
  split_ifs at he' <;> simp_all

/-- The weights of `M(1)` are nonnegative. -/
theorem nonneg_re_of_eigenspace_weightOp_ne_bot {h : ℂ} (hh : weightOp.eigenspace h ≠ ⊥) :
    0 ≤ h.re := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hh
  obtain ⟨e, he⟩ := support_nonempty.2 hp0
  rw [← (mem_eigenspace_weightOp_iff h p).1 hp e he, Complex.natCast_re]
  exact Nat.cast_nonneg _

end QT.Witnesses.Algebra.Vertex.OperatorAlgebra.Basic
