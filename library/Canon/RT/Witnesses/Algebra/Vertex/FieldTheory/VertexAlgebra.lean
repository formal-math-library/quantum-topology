import Canon.Algebra.Vertex.FieldTheory.VertexAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

namespace RT.Witnesses.Algebra.Vertex.FieldTheory.VertexAlgebra

open MvPolynomial

/-- The Fock space `π_0 = ℚ[x_1, x_2, …]` of one free boson (`x_n ↔ γ_{-n}|0⟩`; `x_0` unused). -/
abbrev FockSpace : Type := MvPolynomial ℕ ℚ

/-- `∂/∂x_k` as an endomorphism of `π_0`. -/
abbrev pd (k : ℕ) : Module.End ℚ FockSpace :=
  (pderiv k : Derivation ℚ FockSpace FockSpace).toLinearMap

/-- The Heisenberg modes on `π_0` for `(γ, γ) = a`: `γ_{-n} = x_n ·`, `γ_n = n a ∂/∂x_n` (`n > 0`),
`γ_0 = 0` (momentum zero on `π_0`). -/
def fockMode (a : ℚ) (m : ℤ) : Module.End ℚ FockSpace :=
  if 0 < m then ((m : ℚ) * a) • pd m.toNat
  else if m < 0 then LinearMap.mulLeft ℚ (X (-m).toNat) else 0

theorem fockMode_pos (a : ℚ) {k : ℕ} (hk : 0 < k) :
    fockMode a k = ((k : ℚ) * a) • pd k := by
  rw [fockMode, if_pos (by omega), Int.toNat_natCast, Int.cast_natCast]

theorem fockMode_neg (a : ℚ) {k : ℕ} (hk : 0 < k) :
    fockMode a (-k) = LinearMap.mulLeft ℚ (X k) := by
  rw [fockMode, if_neg (by omega), if_pos (by omega), neg_neg, Int.toNat_natCast]

theorem fockMode_zero (a : ℚ) : fockMode a 0 = 0 := by
  rw [fockMode, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]

/-- Partial derivatives commute. -/
theorem pderiv_lie_pderiv (i j : ℕ) :
    ⁅pd i, pd j⁆ = 0 := by
  rw [← Derivation.commutator_coe_linear_map]
  have : ⁅(pderiv i : Derivation ℚ FockSpace FockSpace), pderiv j⁆ = 0 :=
    MvPolynomial.derivation_ext fun k => by
      rw [Derivation.commutator_apply, Derivation.zero_apply]
      rcases eq_or_ne k j with rfl | hj
      · rcases eq_or_ne k i with rfl | hi
        · rw [pderiv_X_self, pderiv_one, sub_zero]
        · rw [pderiv_X_self, pderiv_one, pderiv_X_of_ne hi, map_zero, sub_zero]
      · rw [pderiv_X_of_ne hj, map_zero, zero_sub, neg_eq_zero]
        rcases eq_or_ne k i with rfl | hi
        · rw [pderiv_X_self, pderiv_one]
        · rw [pderiv_X_of_ne hi, map_zero]
  rw [this]
  rfl

/-- `[∂/∂x_k, x_l] = δ_{kl}`. -/
theorem pderiv_lie_mulX (k l : ℕ) :
    ⁅pd k, LinearMap.mulLeft ℚ (X l : FockSpace)⁆ = if k = l then 1 else 0 := by
  refine LinearMap.ext fun p => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, pderiv_mul,
    add_sub_cancel_right]
  rcases eq_or_ne k l with rfl | h
  · rw [pderiv_X_self, one_mul, if_pos rfl, Module.End.one_apply]
  · rw [pderiv_X_of_ne (Ne.symm h), zero_mul, if_neg h, LinearMap.zero_apply]

/-- Multiplication operators commute. -/
theorem mulX_lie_mulX (k l : ℕ) :
    ⁅LinearMap.mulLeft ℚ (X k : FockSpace), LinearMap.mulLeft ℚ (X l : FockSpace)⁆ = 0 := by
  refine LinearMap.ext fun p => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  simp only [LinearMap.mulLeft_apply, LinearMap.zero_apply]
  ring

theorem smul_lie_end (c : ℚ) (f g : Module.End ℚ FockSpace) : ⁅c • f, g⁆ = c • ⁅f, g⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem lie_smul_end (c : ℚ) (f g : Module.End ℚ FockSpace) : ⁅f, c • g⁆ = c • ⁅f, g⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem lie_skew_end (f g : Module.End ℚ FockSpace) : ⁅f, g⁆ = -⁅g, f⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

/-- The right-hand side of the Heisenberg relations. -/
abbrev heisenbergRHS (a : ℚ) (m n : ℤ) : Module.End ℚ FockSpace :=
  if m + n = 0 then ((m : ℚ) * a) • 1 else 0

theorem fockMode_lie_pos_pos (a : ℚ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ⁅fockMode a k, fockMode a l⁆ = heisenbergRHS a k l := by
  rw [fockMode_pos a hk, fockMode_pos a hl, smul_lie_end, lie_smul_end, pderiv_lie_pderiv,
    smul_zero, smul_zero, heisenbergRHS, if_neg (by omega)]

theorem fockMode_lie_pos_neg (a : ℚ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ⁅fockMode a k, fockMode a (-l)⁆ = heisenbergRHS a k (-l) := by
  rw [fockMode_pos a hk, fockMode_neg a hl, smul_lie_end, pderiv_lie_mulX, heisenbergRHS]
  rcases eq_or_ne k l with rfl | h
  · rw [if_pos rfl, if_pos (by omega), Int.cast_natCast]
  · rw [if_neg h, if_neg (by omega), smul_zero]

theorem fockMode_lie_neg_pos (a : ℚ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ⁅fockMode a (-k), fockMode a l⁆ = heisenbergRHS a (-k) l := by
  rw [fockMode_neg a hk, fockMode_pos a hl, lie_smul_end, lie_skew_end, pderiv_lie_mulX,
    heisenbergRHS]
  rcases eq_or_ne l k with rfl | h
  · rw [if_pos rfl, if_pos (by omega), Int.cast_neg, Int.cast_natCast, smul_neg, neg_mul]
    exact (neg_smul _ _).symm
  · rw [if_neg h, if_neg (by omega), neg_zero, smul_zero]

theorem fockMode_lie_neg_neg (a : ℚ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ⁅fockMode a (-k), fockMode a (-l)⁆ = heisenbergRHS a (-k) (-l) := by
  rw [fockMode_neg a hk, fockMode_neg a hl, mulX_lie_mulX, heisenbergRHS, if_neg (by omega)]

theorem fockMode_lie_zero_left (a : ℚ) (n : ℤ) :
    ⁅fockMode a 0, fockMode a n⁆ = heisenbergRHS a 0 n := by
  rw [fockMode_zero, Ring.lie_def, zero_mul, mul_zero, sub_zero, heisenbergRHS, Int.cast_zero,
    zero_mul, zero_smul, ite_self]

theorem fockMode_lie_zero_right (a : ℚ) (m : ℤ) :
    ⁅fockMode a m, fockMode a 0⁆ = heisenbergRHS a m 0 := by
  rw [fockMode_zero, Ring.lie_def, zero_mul, mul_zero, sub_zero, heisenbergRHS, add_zero]
  split_ifs with h
  · rw [h, Int.cast_zero, zero_mul, zero_smul]
  · rfl

/-- The Heisenberg relations `[γ_m, γ_n] = m a δ_{m+n,0}`. -/
theorem fockMode_lie (a : ℚ) (m n : ℤ) :
    ⁅fockMode a m, fockMode a n⁆ = if m + n = 0 then ((m : ℚ) * a) • 1 else 0 := by
  change _ = heisenbergRHS a m n
  rcases eq_or_ne m 0 with rfl | hm
  · exact fockMode_lie_zero_left a n
  rcases eq_or_ne n 0 with rfl | hn
  · exact fockMode_lie_zero_right a m
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m <;> obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact fockMode_lie_pos_pos a (by omega) (by omega)
  · exact fockMode_lie_pos_neg a (by omega) (by omega)
  · exact fockMode_lie_neg_pos a (by omega) (by omega)
  · exact fockMode_lie_neg_neg a (by omega) (by omega)

/-- The `n`-th coefficient `-γ_n / n` of `-∑ γ_n w^n / n` is `-a ∂/∂x_n` for `n > 0`. -/
theorem fockMode_div (a : ℚ) {j : ℕ} (hj : 0 < j) :
    -algebraMap ℚ ℚ (j : ℚ)⁻¹ • fockMode a (j : ℤ) = (-a) • pd j := by
  rw [fockMode_pos a hj, smul_smul, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  field_simp

/-- `γ_n`, `n > 0`, lowers the weight `∑ n k_n` of `∏ x_n^{k_n}` by `n`, so the coefficient of
`w^q` in `exp(-∑ γ_n w^n / n)` kills every monomial of weight `< q`. -/
theorem coeff_pow_monomial (a : ℚ) (k : ℕ) : ∀ (q : ℕ) (s : ℕ →₀ ℕ) (r : ℚ),
    Finsupp.weight (fun i : ℕ => i) s < q →
    PowerSeries.coeff q ((PowerSeries.mk fun n => if n = 0 then 0 else
      -algebraMap ℚ ℚ (n : ℚ)⁻¹ • fockMode a (n : ℤ)) ^ k) (monomial s r) = 0 := by
  induction k with
  | zero =>
    intro q s r h
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), LinearMap.zero_apply]
  | succ k ih =>
    intro q s r h
    rw [pow_succ, PowerSeries.coeff_mul, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Module.End.mul_apply, PowerSeries.coeff_mk]
    split_ifs with hj
    · rw [LinearMap.zero_apply, map_zero]
    · rw [fockMode_div a (Nat.pos_of_ne_zero hj), LinearMap.smul_apply, map_smul,
        Derivation.coeFn_coe, pderiv_monomial]
      by_cases hs : s x.2 = 0
      · rw [hs, Nat.cast_zero, mul_zero, monomial_zero]
        simp only [map_zero, smul_zero]
      · have hle : Finsupp.single x.2 1 ≤ s := by
          rw [Finsupp.single_le_iff]
          omega
        have hw : Finsupp.weight (fun i : ℕ => i) (s - Finsupp.single x.2 1) + x.2 =
            Finsupp.weight (fun i : ℕ => i) s := by
          conv_rhs => rw [← tsub_add_cancel_of_le hle]
          rw [map_add, Finsupp.weight_single, smul_eq_mul, one_mul]
        rw [ih x.1 _ _ (by omega), smul_zero]

/-- `V_γ(z) : π_0 → π_γ` for `(γ, γ) = a`: the Heisenberg Fock module `π_0 = ℚ[x_1, x_2, …]`
with `γ_{-n} = x_n`, `γ_n = n a ∂/∂x_n`, and `T_γ : π_0 → π_γ` the identification of the
underlying spaces (`π_γ` is `π_0` with `γ_0` acting by `a` and `γ_n`, `n ≠ 0`, as on `π_0`). -/
def fockShift (a : ℚ) : FockShift ℚ FockSpace FockSpace where
  mode := fockMode a
  norm := a
  lie_mode := fockMode_lie a
  mode_zero := fockMode_zero a
  shift := LinearMap.id
  modeQ m := if m = 0 then a • 1 else fockMode a m
  shift_comp_mode n hn := by rw [if_neg hn, LinearMap.id_comp, LinearMap.comp_id]
  modeQ_zero := if_pos rfl
  annihilation_finite v := by
    induction v using MvPolynomial.induction_on' with
    | monomial s r =>
      refine ⟨Finsupp.weight (fun i : ℕ => i) s + 1, fun q hq => ?_⟩
      rw [Module.End.expSeriesCoeff, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun k _ => by
        rw [LinearMap.smul_apply, coeff_pow_monomial a k q s r (by omega), smul_zero]
    | add p p' hp hp' =>
      obtain ⟨N, hN⟩ := hp
      obtain ⟨N', hN'⟩ := hp'
      exact ⟨max N N', fun q hq => by
        rw [map_add, hN q (le_of_max_le_left hq), hN' q (le_of_max_le_right hq), add_zero]⟩

/-- The vertex operator `V_γ(z) : π_0 → π_γ` of the `A₁` root lattice `ℤγ`, `(γ, γ) = 2` (the
lattice vertex algebra of `sl₂` at level one), on the Fock module `π_0 = ℚ[x_1, x_2, …]`.
See more: Frenkel, Langlands correspondence for loop groups, p. 209, formula (7.2-13).
Catalogue: rt-con-vertex-operator. -/
def fockA1 : FockShift ℚ FockSpace FockSpace := fockShift 2

/-- The model is not degenerate: `(γ, γ) = 2 ≠ 0` and `[γ_1, γ_{-1}] = 2`. -/
theorem fockA1_lie_one :
    ⁅fockA1.mode 1, fockA1.mode (-1)⁆ = (2 : ℚ) • 1 := by
  rw [fockA1.lie_mode, if_pos (by norm_num)]
  norm_num [fockA1, fockShift]

end RT.Witnesses.Algebra.Vertex.FieldTheory.VertexAlgebra
