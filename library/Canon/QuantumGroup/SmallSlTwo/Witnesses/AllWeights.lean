/-
The central elements, the trace of K and the nilpotency degree on every simple module.
-/
import Canon.QuantumGroup.SmallSlTwo.Witnesses.CentralBasis

/-!
# The simple modules of `u_ζ(sl₂)` of odd and of even highest weight

For `n < ℓ` the Casimir element acts on `V_n` by `b_i`, for every `i` with `2i ≡ n` modulo `ℓ`.
The representative with `2i < ℓ` is `n / 2` for even `n` and `(ℓ - 2 - n) / 2` for odd `n`, so
that `P_j` acts on `V_n` by `1` or `0` and `N_j`, `N'_j` by `0`.

## Main results

* `QuantumGroup.SmallSlTwo.centreNode_eq_casimirValue_of_modEq`: the congruence `2i ≡ n`.
* `QuantumGroup.SmallSlTwo.simpleRep_centralBasis`: `P_j`, `N_j`, `N'_j` on every `V_n`.
* `QuantumGroup.SmallSlTwo.trace_simpleRep_K_eq`: the trace of `K` on `V_n` is `[n + 1]`.
* `QuantumGroup.SmallSlTwo.simpleRep_E_pow_succ`, `simpleRep_E_pow_ne_zero` and the same for `F`:
  on `V_n` both generators are nilpotent of order exactly `n + 1`.
* `QuantumGroup.SmallSlTwo.eq_simpleRep_of_K_F`: the weights and `F` determine `E`.
* `QuantumGroup.SmallSlTwo.eq_simpleRep_of_F`: `F` and a weight vector `v_0` determine `V_n`.
* `QuantumGroup.SmallSlTwo.eq_simpleRep_of_E_F`, `eq_simpleRep_of_K_E`: any two of the generators
  determine the third.
* `QuantumGroup.SmallSlTwo.simpleRep_zero_eq_counit`: `V_0` is the counit.
-/

noncomputable section

open Polynomial

universe u

namespace QuantumGroup

namespace SmallSlTwo

open scoped Classical

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] isSmallRoot

/-- The `i` with `2i < ℓ` for which `b_i` is the scalar of the Casimir element on `V_n`. -/
def halfWeight (n : ℕ) : ℕ :=
  if Even n then n / 2 else (ℓ - 2 - n) / 2

omit hodd in
/-- `b_i` is the scalar of `V_n` whenever `2i ≡ n` modulo `ℓ`. -/
theorem centreNode_eq_casimirValue_of_modEq {i n : ℕ} (h : 2 * i ≡ n [MOD ℓ]) :
    centreNode ζ i = casimirValue ζ n := by
  have hp : (ζ : k) ^ (2 * i + 1) = (ζ : k) ^ (n + 1) := by
    rw [pow_eq_pow_mod (2 * i + 1) hζ.out.pow_eq_one, pow_eq_pow_mod (n + 1) hζ.out.pow_eq_one,
      show (2 * i + 1) % ℓ = (n + 1) % ℓ from h.add_right 1]
  simp only [centreNode, casimirValue, inv_pow, hp]

/-- `2 (halfWeight n) < ℓ` for `n < ℓ`. -/
theorem two_mul_halfWeight_lt {n : ℕ} (hn : n < ℓ) : 2 * halfWeight ℓ n < ℓ := by
  obtain ⟨t, ht⟩ := hodd.out
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp [halfWeight] <;> omega

/-- The scalar of `V_n` is `b_(halfWeight n)`. -/
theorem centreNode_halfWeight {n : ℕ} (hn : n < ℓ) :
    centreNode ζ (halfWeight ℓ n) = casimirValue ζ n := by
  obtain ⟨t, ht⟩ := hodd.out
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [halfWeight, centreNode]
  · have hm : halfWeight ℓ (2 * m + 1) = ℓ - 1 - (t + m + 1) := by
      simp [halfWeight]; omega
    rw [hm, centreNode_symm ζ ℓ (by omega)]
    refine centreNode_eq_casimirValue_of_modEq ζ ℓ ?_
    show (2 * (t + m + 1)) % ℓ = (2 * m + 1) % ℓ
    rw [show 2 * (t + m + 1) = 2 * m + 1 + ℓ by omega, Nat.add_mod_right]

/-- A polynomial in `C` acts on every `V_n` by its value at the scalar of `V_n`. -/
theorem simpleRep_aeval_casimir (hℓ : 1 < ℓ) (n : ℕ) (hn : n < ℓ) (f : k[X]) :
    simpleRep ζ ℓ n hn (aeval (casimir ζ ℓ) f) = f.eval (casimirValue ζ n) • 1 := by
  rw [← aeval_algHom_apply, simpleRep_casimir ζ ℓ hℓ, ← Algebra.algebraMap_eq_smul_one,
    aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one]

/-- On `V_n`, `n < ℓ`, the element `P_j` is `1` or `0` as `j` is `halfWeight n` or not, and
`N_j`, `N'_j` are `0`. -/
theorem simpleRep_centralBasis (hℓ : 1 < ℓ) {n j : ℕ} (hn : n < ℓ) (hj : 2 * j < ℓ) :
    simpleRep ζ ℓ n hn (centralP ζ ℓ j) = (if halfWeight ℓ n = j then (1 : k) else 0) • 1 ∧
      simpleRep ζ ℓ n hn (centralN ζ ℓ j) = 0 ∧
      simpleRep ζ ℓ n hn (centralN' ζ ℓ j) = 0 := by
  have h := two_mul_halfWeight_lt ℓ hn
  have hN : simpleRep ζ ℓ n hn (centralN ζ ℓ j) = 0 := by
    rw [centralN, simpleRep_aeval_casimir ζ ℓ hℓ, ← centreNode_halfWeight ζ ℓ hn,
      (nilpotentPoly_eval ζ ℓ hℓ h hj).1, zero_smul]
  refine ⟨?_, hN, by rw [centralN', map_mul, hN, mul_zero]⟩
  rw [centralP, simpleRep_aeval_casimir ζ ℓ hℓ, ← centreNode_halfWeight ζ ℓ hn,
    (projectionPoly_eval ζ ℓ hℓ h hj).1]

/-- The trace of `K` on `V_n` is `[n + 1]`, for every `n < ℓ`. -/
theorem trace_simpleRep_K_eq (n : ℕ) (hn : n < ℓ) :
    LinearMap.trace k (Fin (n + 1) → k) (simpleRep ζ ℓ n hn (K ζ ℓ)) =
      balancedInt ζ ((n + 1 : ℕ) : ℤ) := by
  rw [show simpleRep ζ ℓ n hn (K ζ ℓ) = Matrix.toLin' (kMatrix ζ n) by
    simp [simpleRep]; rfl, Matrix.trace_toLin'_eq, kMatrix, Matrix.trace_diagonal,
    balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul, Int.natAbs_natCast,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- A power of `E` acts on `V_n` by the power of its matrix. -/
theorem simpleRep_E_pow (n : ℕ) (hn : n < ℓ) (m : ℕ) :
    simpleRep ζ ℓ n hn (E ζ ℓ ^ m) = Matrix.toLinAlgEquiv' (eMatrix ζ n ^ m) := by
  rw [map_pow, simpleRep, AlgHom.comp_apply, lift_E]
  exact (map_pow Matrix.toLinAlgEquiv' _ _).symm

/-- A power of `F` acts on `V_n` by the power of its matrix. -/
theorem simpleRep_F_pow (n : ℕ) (hn : n < ℓ) (m : ℕ) :
    simpleRep ζ ℓ n hn (F ζ ℓ ^ m) = Matrix.toLinAlgEquiv' (fMatrix n ^ m) := by
  rw [map_pow, simpleRep, AlgHom.comp_apply, lift_F]
  exact (map_pow Matrix.toLinAlgEquiv' _ _).symm

/-- `E^(n+1) = 0` on `V_n`. -/
theorem simpleRep_E_pow_succ (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (E ζ ℓ ^ (n + 1)) = 0 := by
  have h : eMatrix ζ n ^ (n + 1) = 0 :=
    pow_eq_zero_of_superdiagonal (fun _ _ hij => if_neg hij) le_rfl
  rw [simpleRep_E_pow, h, map_zero]

/-- `F^(n+1) = 0` on `V_n`. -/
theorem simpleRep_F_pow_succ (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (F ζ ℓ ^ (n + 1)) = 0 := by
  have h : ((fMatrix (k := k) n).transpose) ^ (n + 1) = 0 :=
    pow_eq_zero_of_superdiagonal (fun _ _ hij => if_neg hij) le_rfl
  rw [← Matrix.transpose_pow] at h
  rw [simpleRep_F_pow, Matrix.transpose_eq_zero.mp h, map_zero]

/-- `F^n ≠ 0` on `V_n`. -/
theorem simpleRep_F_pow_ne_zero (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (F ζ ℓ ^ n) ≠ 0 := by
  have key : ∀ (m : ℕ) (hm : m < n + 1),
      simpleRep ζ ℓ n hn (F ζ ℓ ^ m) (Pi.single ⟨0, by omega⟩ 1) = Pi.single ⟨m, hm⟩ 1 := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      rw [pow_succ', map_mul, Module.End.mul_apply, ih (by omega),
        simpleRep_F_single ζ ℓ n hn m hm]
  intro h
  have h1 := congrFun (key n (by omega)) ⟨n, by omega⟩
  rw [h] at h1
  simp at h1

/-- `E^n ≠ 0` on `V_n`. -/
theorem simpleRep_E_pow_ne_zero (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (E ζ ℓ ^ n) ≠ 0 := by
  have key : ∀ m : ℕ, m ≤ n → ∃ c : k, c ≠ 0 ∧
      simpleRep ζ ℓ n hn (E ζ ℓ ^ m) (Pi.single (Fin.last n) 1) =
        c • Pi.single (⟨n - m, by omega⟩ : Fin (n + 1)) 1 := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨1, one_ne_zero, by simp [Fin.last]⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc, h⟩ := ih (by omega)
      refine ⟨c * eWeight ζ n (n - m), mul_ne_zero hc
        (eWeight_ne_zero ζ ℓ hn (by omega) (by omega)), ?_⟩
      have e := simpleRep_E_single_succ ζ ℓ n hn (n - (m + 1)) (by omega)
      simp only [show n - (m + 1) + 1 = n - m by omega] at e
      rw [pow_succ', map_mul, Module.End.mul_apply, h, map_smul, e, smul_smul]
  intro h
  obtain ⟨c, hc, hc'⟩ := key n le_rfl
  rw [h] at hc'
  exact hc (by simpa using (congrFun hc' ⟨n - n, by omega⟩).symm)

/-- For `n + 1 < ℓ`, the weights and the action of `F` determine the action of `E`: a
representation that agrees with `V_n` on `K` and `F` is `V_n`. -/
theorem eq_simpleRep_of_K_F {n : ℕ} (hn : n + 1 < ℓ)
    {ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k)}
    (hK : ρ (K ζ ℓ) = simpleRep ζ ℓ n (by omega) (K ζ ℓ))
    (hF : ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ)) :
    ρ = simpleRep ζ ℓ n (by omega) := by
  set σ := simpleRep ζ ℓ n (by omega)
  refine algHom_ext ζ ℓ (sub_eq_zero.1 ?_) hF hK
  set D := ρ (E ζ ℓ) - σ (E ζ ℓ)
  have hDF : D * σ (F ζ ℓ) = σ (F ζ ℓ) * D := by
    have h1 := congrArg ρ (E_mul_F_sub ζ ℓ)
    have h2 := congrArg σ (E_mul_F_sub ζ ℓ)
    simp only [map_sub, map_mul, map_smul, map_pow, hK, hF] at h1 h2
    rw [← h2, sub_eq_sub_iff_sub_eq_sub] at h1
    simpa only [D, sub_mul, mul_sub] using h1
  have hDK : σ (K ζ ℓ) * D = (ζ : k) ^ 2 • (D * σ (K ζ ℓ)) := by
    have h1 := congrArg ρ (K_mul_E ζ ℓ)
    have h2 := congrArg σ (K_mul_E ζ ℓ)
    simp only [map_mul, map_smul, hK] at h1 h2
    simp only [D, mul_sub, sub_mul, smul_sub, h1, h2]
  have hv : ∀ (i : ℕ) (hi : i < n + 1), D (Pi.single ⟨i, hi⟩ 1) = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h := LinearMap.congr_fun hDK (Pi.single ⟨0, hi⟩ 1)
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
        simpleRep_K_single, map_smul, smul_smul] at h
      funext j
      have hj := congrFun h j
      rw [simpleRep_K_apply, Pi.smul_apply, smul_eq_mul] at hj
      by_contra hne
      have e := mul_right_cancel₀ hne hj
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_inj, ← zpow_natCast,
        ← zpow_add] at e
      have e1 : ζ ^ (2 * ((j : ℕ) + 1)) = 1 := by
        rw [← zpow_natCast]
        have : ζ ^ (((n : ℤ) - 2 * ((j : ℕ) : ℤ)) + ((2 * ((j : ℕ) + 1) : ℕ) : ℤ)) =
            ζ ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) := by
          refine Eq.trans ?_ e.symm
          congr 1
          push_cast
          ring
        rw [zpow_add] at this
        exact mul_eq_left.1 this
      have hdvd : ℓ ∣ 2 * ((j : ℕ) + 1) := (hζ.out.pow_eq_one_iff_dvd _).1 (by
        rw [← Units.val_pow_eq_pow_val, e1, Units.val_one])
      have := Nat.le_of_dvd (by omega)
        (((Nat.coprime_two_left.mpr hodd.out).symm).dvd_of_dvd_mul_left hdvd)
      omega
    | succ i ih =>
      intro hi
      rw [← simpleRep_F_single ζ ℓ n (by omega) i hi]
      show (D * σ (F ζ ℓ)) (Pi.single ⟨i, by omega⟩ 1) = 0
      rw [hDF, Module.End.mul_apply, ih (by omega), map_zero]
  refine LinearMap.ext fun x => ?_
  rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul, hv _ (Fin.isLt _), smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

/-- For `n + 1 < ℓ`, the action of `F` and the fact that `v_0` is a weight vector determine the
whole module: the weight of `v_0` is forced to be `ζ^n`, as the trace of `E F - F E` vanishes. -/
theorem eq_simpleRep_of_F {n : ℕ} (hn : n + 1 < ℓ)
    {ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k)} {c : k}
    (hF : ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ))
    (hc : ρ (K ζ ℓ) (Pi.single 0 1) = c • Pi.single 0 1) :
    ρ = simpleRep ζ ℓ n (by omega) := by
  refine eq_simpleRep_of_K_F ζ ℓ hn ?_ hF
  set q : k := ((ζ : k) ^ 2)⁻¹ with hqdef
  have hKi : ∀ (i : ℕ) (hi : i < n + 1),
      ρ (K ζ ℓ) (Pi.single ⟨i, hi⟩ 1) = (c * q ^ i) • Pi.single ⟨i, hi⟩ 1 := by
    intro i
    induction i with
    | zero => intro hi; simpa using hc
    | succ i ih =>
      intro hi
      rw [← simpleRep_F_single ζ ℓ n (by omega) i hi, ← hF, ← Module.End.mul_apply, ← map_mul,
        K_mul_F, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, ih (by omega),
        map_smul, smul_smul]
      congr 1
      ring
  have hpow : ∀ (m i : ℕ) (hi : i < n + 1),
      ρ (K ζ ℓ ^ m) (Pi.single ⟨i, hi⟩ 1) = (c * q ^ i) ^ m • Pi.single ⟨i, hi⟩ 1 := by
    intro m
    induction m with
    | zero => intro i hi; simp
    | succ m ih =>
      intro i hi
      rw [pow_succ, map_mul, Module.End.mul_apply, hKi, map_smul, ih, smul_smul, ← pow_succ']
  have htr : ∀ m : ℕ, LinearMap.trace k _ (ρ (K ζ ℓ ^ m)) =
      c ^ m * ∑ i ∈ Finset.range (n + 1), (q ^ m) ^ i := fun m => by
    rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (n + 1))), Finset.mul_sum,
      Finset.sum_range, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      hpow m i i.isLt]
    simp only [Fin.eta, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have hζ0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hℓ : 1 < ℓ := by omega
  have hcℓ : c ^ ℓ = 1 := by
    have h := hpow ℓ 0 (by omega)
    rw [K_pow, map_one, Module.End.one_apply, pow_zero, mul_one] at h
    simpa using (congrFun h ⟨0, by omega⟩).symm
  have hc0 : c ≠ 0 := fun h => by simp [h, (order_pos ℓ).ne'] at hcℓ
  have hqinv : q ^ (ℓ - 1) = (ζ : k) ^ 2 := by
    rw [hqdef, inv_pow, sq_pow_sub_one, inv_inv]
  have hcinv : c ^ (ℓ - 1) = c⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel (order_pos ℓ), hcℓ])
  set S := ∑ i ∈ Finset.range (n + 1), ((ζ : k) ^ 2) ^ i
  have hflip : ((ζ : k) ^ 2) ^ n * ∑ i ∈ Finset.range (n + 1), q ^ i = S := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - 1 - i = n - i by omega, hqdef, inv_pow, ← div_eq_mul_inv,
      div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hζ0)), ← pow_add, Nat.add_sub_cancel' hi']
  have hS : S ≠ 0 := fun h => by
    have h1 := geom_sum_mul ((ζ : k) ^ 2) (n + 1)
    rw [show (∑ i ∈ Finset.range (n + 1), ((ζ : k) ^ 2) ^ i) = 0 from h, zero_mul] at h1
    exact (isPrimitiveRoot_sq ζ ℓ).pow_ne_one_of_pos_of_lt (by omega) hn (sub_eq_zero.1 h1.symm)
  have htrace : c * ∑ i ∈ Finset.range (n + 1), q ^ i = c⁻¹ * S := by
    have h := congrArg (fun a => LinearMap.trace k _ (ρ a)) (E_mul_F_sub ζ ℓ)
    simp only [map_sub, map_smul, map_mul] at h
    rw [LinearMap.trace_mul_comm k (ρ (E ζ ℓ)), sub_self, eq_comm, smul_eq_zero] at h
    have h' := sub_eq_zero.1 (h.resolve_left (inv_ne_zero (sub_inv_ne_zero ζ ℓ hℓ)))
    rw [htr, hcinv, hqinv] at h'
    have h1 := htr 1
    rw [pow_one, pow_one, pow_one] at h1
    rwa [h1] at h'
  have hc2 : c ^ 2 = ((ζ : k) ^ n) ^ 2 := by
    have h : c ^ 2 * S = ((ζ : k) ^ 2) ^ n * S := by
      conv_lhs => rw [← hflip]
      linear_combination (c * ((ζ : k) ^ 2) ^ n) * htrace +
        ((ζ : k) ^ 2) ^ n * S * mul_inv_cancel₀ hc0
    rw [mul_right_cancel₀ hS h, ← pow_mul, ← pow_mul, mul_comm]
  have hcn : c = (ζ : k) ^ n := by
    obtain ⟨t, ht⟩ := hodd.out
    have hn' : ((ζ : k) ^ n) ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.out.pow_eq_one, one_pow]
    have e1 : c * c ^ ℓ = (c ^ 2) ^ (t + 1) := by
      rw [← pow_succ', ← pow_mul]; congr 1; omega
    have e2 : (ζ : k) ^ n * ((ζ : k) ^ n) ^ ℓ = (((ζ : k) ^ n) ^ 2) ^ (t + 1) := by
      rw [← pow_succ', ← pow_mul _ 2]; congr 1; omega
    rw [hcℓ, mul_one] at e1
    rw [hn', mul_one] at e2
    rw [e1, hc2, ← e2]
  refine (Pi.basisFun k (Fin (n + 1))).ext fun i => ?_
  rw [Pi.basisFun_apply, simpleRep_K_single, hKi i i.isLt, hcn, hqdef]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hζ0, zpow_natCast, inv_pow, ← pow_mul,
    show (2 : ℤ) * ((i : ℕ) : ℤ) = ((2 * (i : ℕ) : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    div_eq_mul_inv]

/-- For `n + 1 < ℓ`, `E` and `F` determine `K`: the vector `v_0` spans the kernel of `E`, so it is
a weight vector of every representation that agrees with `V_n` on `E` and `F`. -/
theorem eq_simpleRep_of_E_F {n : ℕ} (hn : n + 1 < ℓ)
    {ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k)}
    (hE : ρ (E ζ ℓ) = simpleRep ζ ℓ n (by omega) (E ζ ℓ))
    (hF : ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ)) :
    ρ = simpleRep ζ ℓ n (by omega) := by
  have h := congrArg (fun a => ρ a (Pi.single 0 1)) (K_mul_E ζ ℓ)
  simp only [map_mul, map_smul, hE, Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [show simpleRep ζ ℓ n (by omega) (E ζ ℓ) (Pi.single (0 : Fin (n + 1)) 1) = 0 from
    simpleRep_E_single_zero ζ ℓ n (by omega), map_zero, eq_comm, smul_eq_zero] at h
  have h0 := h.resolve_left (pow_ne_zero _ ζ.ne_zero)
  refine eq_simpleRep_of_F ζ ℓ hn (c := ρ (K ζ ℓ) (Pi.single 0 1) 0) hF (funext fun j => ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = 0
  · rw [hj, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne hj, mul_zero]
    have hj' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun e => hj (Fin.ext (by simpa using e))
    have hj1 : (j : ℕ) - 1 + 1 < n + 1 := by omega
    have hv := congrFun h0 ⟨(j : ℕ) - 1, by omega⟩
    rw [simpleRep_E_apply, dif_pos hj1, Pi.zero_apply, mul_eq_zero] at hv
    simp only [Nat.sub_add_cancel hj', Fin.eta] at hv
    exact hv.resolve_left (eWeight_ne_zero ζ ℓ (show n < ℓ by omega) hj' (Nat.lt_succ_iff.1 j.isLt))

/-- For `n + 1 < ℓ`, `E` and `K` determine `F`. -/
theorem eq_simpleRep_of_K_E {n : ℕ} (hn : n + 1 < ℓ)
    {ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k)}
    (hK : ρ (K ζ ℓ) = simpleRep ζ ℓ n (by omega) (K ζ ℓ))
    (hE : ρ (E ζ ℓ) = simpleRep ζ ℓ n (by omega) (E ζ ℓ)) :
    ρ = simpleRep ζ ℓ n (by omega) := by
  set σ := simpleRep ζ ℓ n (by omega)
  refine algHom_ext ζ ℓ hE (sub_eq_zero.1 ?_) hK
  set D := ρ (F ζ ℓ) - σ (F ζ ℓ)
  have hED : σ (E ζ ℓ) * D = D * σ (E ζ ℓ) := by
    have h1 := congrArg ρ (E_mul_F_sub ζ ℓ)
    have h2 := congrArg σ (E_mul_F_sub ζ ℓ)
    simp only [map_sub, map_mul, map_smul, map_pow, hK, hE] at h1 h2
    rw [← h2, sub_eq_sub_iff_sub_eq_sub] at h1
    simpa only [D, sub_mul, mul_sub] using h1
  have hKD : σ (K ζ ℓ) * D = ((ζ : k) ^ 2)⁻¹ • (D * σ (K ζ ℓ)) := by
    have h1 := congrArg ρ (K_mul_F ζ ℓ)
    have h2 := congrArg σ (K_mul_F ζ ℓ)
    simp only [map_mul, map_smul, hK] at h1 h2
    simp only [D, mul_sub, sub_mul, smul_sub, h1, h2]
  have hlast : D (Pi.single (Fin.last n) 1) = 0 := by
    have h := LinearMap.congr_fun hKD (Pi.single (Fin.last n) 1)
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, simpleRep_K_single,
      map_smul, smul_smul, Fin.val_last] at h
    funext j
    have hj := congrFun h j
    rw [simpleRep_K_apply, Pi.smul_apply, smul_eq_mul] at hj
    by_contra hne
    have e := mul_right_cancel₀ hne hj
    rw [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, ← Units.val_mul, Units.val_inj,
      ← zpow_natCast, ← zpow_neg, ← zpow_add] at e
    have hjn := j.isLt
    have e1 : ζ ^ (2 * (n + 1 - (j : ℕ))) = 1 := by
      rw [← zpow_natCast]
      have : ζ ^ ((-((2 : ℕ) : ℤ) + ((n : ℤ) - 2 * (n : ℤ))) +
          ((2 * (n + 1 - (j : ℕ)) : ℕ) : ℤ)) =
          ζ ^ (-((2 : ℕ) : ℤ) + ((n : ℤ) - 2 * (n : ℤ))) := by
        refine Eq.trans ?_ e
        congr 1
        push_cast [Nat.cast_sub hjn.le]
        ring
      rw [zpow_add] at this
      exact mul_eq_left.1 this
    have hdvd : ℓ ∣ 2 * (n + 1 - (j : ℕ)) := (hζ.out.pow_eq_one_iff_dvd _).1 (by
      rw [← Units.val_pow_eq_pow_val, e1, Units.val_one])
    have := Nat.le_of_dvd (by omega)
      (((Nat.coprime_two_left.mpr hodd.out).symm).dvd_of_dvd_mul_left hdvd)
    omega
  have hv : ∀ (d i : ℕ) (hi : i < n + 1), i + d = n → D (Pi.single ⟨i, hi⟩ 1) = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi hd
      rw [show (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simpa using hd)]
      exact hlast
    | succ d ih =>
      intro i hi hd
      have hi1 : i + 1 < n + 1 := by omega
      have h := LinearMap.congr_fun hED (Pi.single ⟨i + 1, hi1⟩ 1)
      rw [Module.End.mul_apply, Module.End.mul_apply, ih (i + 1) hi1 (by omega), map_zero,
        simpleRep_E_single_succ ζ ℓ n (by omega) i hi1, map_smul, eq_comm, smul_eq_zero] at h
      exact h.resolve_left (eWeight_ne_zero ζ ℓ (show n < ℓ by omega) (by omega) (by omega))
  refine LinearMap.ext fun x => ?_
  rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul, hv (n - (_ : Fin (n + 1))) _ (Fin.isLt _)
    (Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Fin.isLt _))), smul_zero, Finset.sum_const_zero,
    LinearMap.zero_apply]

/-- `V_0` is the counit. -/
theorem simpleRep_zero_eq_counit (h0 : 0 < ℓ) (x : SmallSlTwo ζ ℓ) :
    simpleRep ζ ℓ 0 h0 x = Coalgebra.counit (R := k) x • 1 := by
  have h : simpleRep ζ ℓ 0 h0 =
      (Algebra.ofId k (Module.End k (Fin (0 + 1) → k))).comp (counitAlgHom ζ ℓ) := by
    refine algHom_ext ζ ℓ ?_ ?_ ?_ <;>
      · refine LinearMap.ext fun v => funext fun i => ?_
        rw [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
        fin_cases i
        simp [counitAlgHom, simpleRep_K_apply, simpleRep_E_apply, simpleRep_F_apply]
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  rfl

end SmallSlTwo

end QuantumGroup

end
