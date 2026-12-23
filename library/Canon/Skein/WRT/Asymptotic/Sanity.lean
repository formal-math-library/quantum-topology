import Canon.Skein.WRT.Asymptotic
import Canon.Skein.WRT.Asymptotic.Widening.ExampleThreeTorusLoop
import Canon.Skein.Module.ThreeManifold
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Set Filter Polynomial QuantumSl2 unitInterval Topology
open scoped Manifold ContDiff

namespace WRT.AsymptoticSanity

open WRT Kauffman

/-- `1 + 1/m` has denominator `m` for `m = 2^(n+1)`. -/
lemma den_one_add_inv_two_pow (n : ℕ) :
    ((1 : ℚ) + 1 / ((2 ^ (n + 1) : ℕ) : ℚ)).den = 2 ^ (n + 1) := by
  have hm : (0 : ℤ) < (2 ^ (n + 1) : ℕ) := by positivity
  have e : (1 : ℚ) + 1 / ((2 ^ (n + 1) : ℕ) : ℚ) =
      (((2 ^ (n + 1) + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ (n + 1) : ℕ) : ℤ) : ℚ) := by
    push_cast; field_simp
  have hc : Nat.Coprime (((2 ^ (n + 1) + 1 : ℕ) : ℤ)).natAbs (((2 ^ (n + 1) : ℕ) : ℤ)).natAbs := by
    simp only [Int.natAbs_natCast]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have := Rat.den_div_eq_of_coprime hm hc
  rw [e]; exact_mod_cast this

/-- The sequence `θ_n = 1 + 1/2^n` (`n ≥ 1`; index `n - 1` here), `p_n = 2^n`.
See more: marche-sqrt-minus-one, §5, unnumbered (opening of the section), pdf p. 13. -/
def testSeq : AdmissibleSequence where
  limit := 1
  shift := 1
  p n := 2 ^ (n + 1)
  even n := even_two.pow_of_ne_zero (by omega)
  strictMono := fun a b h => Nat.pow_lt_pow_right (by norm_num) (by omega)
  den_eq n := den_one_add_inv_two_pow n

/-- `1 + 1/m` has denominator `m` for `m = 2(n+1)`. -/
lemma den_one_add_inv_two_mul (n : ℕ) :
    ((1 : ℚ) + 1 / ((2 * (n + 1) : ℕ) : ℚ)).den = 2 * (n + 1) := by
  have hm : (0 : ℤ) < (2 * (n + 1) : ℕ) := by positivity
  have e : (1 : ℚ) + 1 / ((2 * (n + 1) : ℕ) : ℚ) =
      (((2 * (n + 1) + 1 : ℕ) : ℤ) : ℚ) / (((2 * (n + 1) : ℕ) : ℤ) : ℚ) := by
    push_cast; field_simp
  have hc : Nat.Coprime (((2 * (n + 1) + 1 : ℕ) : ℤ)).natAbs (((2 * (n + 1) : ℕ) : ℤ)).natAbs := by
    simp only [Int.natAbs_natCast]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have := Rat.den_div_eq_of_coprime hm hc
  rw [e]; exact_mod_cast this

/-- The source's example `θ_n = 1 + 1/(2n)`, `p_n = 2n` (`n ≥ 1`; index `n - 1` here, so
`p n = 2(n+1)`), the admissible sequence of roots converging to `-1` (from [MN07]).
See more: marche-sqrt-minus-one, §5, unnumbered (opening of the section), pdf p. 13. -/
def twoNSeq : AdmissibleSequence where
  limit := 1
  shift := 1
  p n := 2 * (n + 1)
  even n := even_two_mul _
  strictMono := fun a b h => show 2 * (a + 1) < 2 * (b + 1) by omega
  den_eq n := den_one_add_inv_two_mul n

/-- Test (the source's example): `θ_n = 1 + 1/(2n)`, `p_n = 2n`, is admissible with limit `1`.
Catalogue: qt-def-admissible-sequence-of-roots-converging-to-a-rational-point. -/
theorem test_admissible_two_n : ∃ θ : AdmissibleSequence, θ.limit = 1 ∧
    ∀ n, θ.p n = 2 * (n + 1) ∧ θ.theta n = 1 + 1 / (2 * (n + 1)) :=
  ⟨twoNSeq, rfl, fun n => ⟨rfl, by simp only [AdmissibleSequence.theta, twoNSeq]; push_cast; rfl⟩⟩

/-- A second model: `θ_n = 1 + 1/2^n`, `p_n = 2^n`, is an admissible sequence with limit `1`.
Catalogue: qt-def-admissible-sequence-of-roots-converging-to-a-rational-point. -/
theorem test_admissible :
    ∃ θ : AdmissibleSequence, θ.limit = 1 ∧ ∀ n, θ.theta n = 1 + 1 / 2 ^ (n + 1) :=
  ⟨testSeq, rfl, fun n => by simp [AdmissibleSequence.theta, testSeq]⟩

/-- Characterisation: `θ_n → a/b` in `ℝ`.
Catalogue: qt-def-admissible-sequence-of-roots-converging-to-a-rational-point. -/
theorem tendsto_theta (θ : AdmissibleSequence) :
    Tendsto (fun n => (θ.theta n : ℝ)) atTop (𝓝 (θ.limit : ℝ)) := by
  have h : Tendsto (fun n => (θ.shift : ℝ) / (θ.p n : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds
      (tendsto_natCast_atTop_atTop.comp θ.strictMono.tendsto_atTop)
  simpa [AdmissibleSequence.theta] using (tendsto_const_nhds (x := (θ.limit : ℝ))).add h

/-- Non-instance: `θ_1 = 1 + 2/2` has denominator `1`, not `p_1 = 2`.
Catalogue: qt-def-admissible-sequence-of-roots-converging-to-a-rational-point. -/
theorem not_admissible_one_two :
    ¬ ∃ θ : AdmissibleSequence, θ.limit = 1 ∧ θ.shift = 2 ∧ θ.p 0 = 2 := by
  rintro ⟨θ, h1, h2, h3⟩
  have := θ.den_eq 0
  rw [h1, h2, h3] at this
  norm_num at this

/-- Property: every `p_n` of an admissible sequence is positive. -/
theorem p_pos (θ : AdmissibleSequence) (n : ℕ) : 0 < θ.p n := by
  rw [← θ.den_eq n]
  exact Rat.den_pos _

/-- Property: every `p_n` of an admissible sequence is even. -/
theorem p_even (θ : AdmissibleSequence) (n : ℕ) : Even (θ.p n) :=
  θ.even n

/-- Property: the reduced denominator of `θ_n` is `p_n`. -/
theorem theta_den (θ : AdmissibleSequence) (n : ℕ) : (θ.theta n).den = θ.p n :=
  θ.den_eq n

/-- Property: the reduced numerator of `θ_n` is odd, its denominator `p_n` being even. -/
theorem theta_num_odd (θ : AdmissibleSequence) (n : ℕ) : Odd (θ.theta n).num := by
  have hc : Nat.Coprime (θ.theta n).num.natAbs (θ.theta n).den := (θ.theta n).reduced
  rw [theta_den] at hc
  obtain ⟨k, hk⟩ := θ.even n
  rw [← Int.natAbs_odd, ← Nat.not_even_iff_odd]
  intro he
  have h2 : 2 ∣ Nat.gcd (θ.theta n).num.natAbs (θ.p n) :=
    Nat.dvd_gcd he.two_dvd ⟨k, by omega⟩
  rw [hc] at h2
  omega

/-- `θ_n / 2` has reduced denominator `2 p_n`. -/
lemma half_theta_den (θ : AdmissibleSequence) (n : ℕ) : (θ.theta n / 2).den = 2 * θ.p n := by
  have hodd := theta_num_odd θ n
  have hd := theta_den θ n
  have hp := p_pos θ n
  have hpos : (0 : ℤ) < ((2 * θ.p n : ℕ) : ℤ) := by positivity
  have hc : Nat.Coprime (θ.theta n).num.natAbs (((2 * θ.p n : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact Nat.coprime_two_right.2 (Int.natAbs_odd.2 hodd)
    · rw [← hd]
      exact (θ.theta n).reduced
  have e : θ.theta n / 2 = ((θ.theta n).num : ℚ) / (((2 * θ.p n : ℕ) : ℤ) : ℚ) := by
    have hp' : ((θ.p n : ℕ) : ℚ) ≠ 0 := by positivity
    conv_lhs => rw [← Rat.num_div_den (θ.theta n), hd]
    push_cast
    field_simp
  rw [e]
  exact_mod_cast Rat.den_div_eq_of_coprime hpos hc

/-- Property (the root of level `n`): `A = e^{iπ θ_n}` is a primitive `2 p_n`-th root of unity. -/
theorem root_isPrimitiveRoot (θ : AdmissibleSequence) (n : ℕ) :
    IsPrimitiveRoot (θ.root n : ℂ) (2 * θ.p n) := by
  have h := Complex.isPrimitiveRoot_exp_rat (θ.theta n / 2)
  rw [half_theta_den] at h
  convert h using 1
  simp only [AdmissibleSequence.root, Kauffman.expPiIUnit, Units.val_mk0]
  congr 1
  push_cast
  ring

/-- Property (the root of level `n`): `A = e^{iπ θ_n}` has order exactly `2 p_n`. -/
theorem orderOf_root (θ : AdmissibleSequence) (n : ℕ) : orderOf (θ.root n) = 2 * θ.p n := by
  rw [← orderOf_units]
  exact (root_isPrimitiveRoot θ n).eq_orderOf.symm

/-- Value: the sequence built from the data `(a/b, ζ, p)` has terms `θ_n = a/b + ζ/p_n`. -/
theorem theta_mk (a ζ : ℚ) (p : ℕ → ℕ) (he : ∀ n, Even (p n)) (hs : StrictMono p)
    (hd : ∀ n, (a + ζ / p n).den = p n) (n : ℕ) :
    (AdmissibleSequence.mk a ζ p he hs hd).theta n = a + ζ / p n :=
  rfl

/-- Value: for the sequence `θ_n = 1 + 1/2^n` the first term is `θ_1 = 3/2`. -/
theorem testSeq_theta_zero : testSeq.theta 0 = 3 / 2 := by
  simp only [AdmissibleSequence.theta, testSeq]
  norm_num

/-- Value: for the source's sequence `θ_n = 1 + 1/(2n)` the second term is `θ_2 = 5/4`. -/
theorem twoNSeq_theta_one : twoNSeq.theta 1 = 5 / 4 := by
  simp only [AdmissibleSequence.theta, twoNSeq]
  norm_num

/-- Test (BHMV root): for the sequence, `A = e^{iπ θ_1} = e^{3πi/2} = -i`.
Catalogue: qt-con-reshetikhin-turaev-bhmv-tqft-from-the-kauffman-bracket. -/
theorem testSeq_root_zero : (testSeq.root 0 : ℂ) = -Complex.I := by
  have e : (Real.pi : ℂ) * Complex.I * (((testSeq.theta 0 : ℚ) : ℝ) : ℂ) =
      Real.pi * Complex.I + Real.pi / 2 * Complex.I := by
    simp only [AdmissibleSequence.theta, testSeq]; push_cast; ring
  simp only [AdmissibleSequence.root, Kauffman.expPiIUnit, Units.val_mk0]
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring

/-- The WZW level at `p = 8` is `8/2 - 2 = 2`.
Catalogue: qt-con-reshetikhin-turaev-bhmv-tqft-from-the-kauffman-bracket. -/
theorem testSeq_level_two : testSeq.level 2 = 2 := by
  simp [AdmissibleSequence.level, testSeq]

/-- The level `k_n` of the WZW model satisfies `p_n = 2 (k_n + 2)`. -/
theorem two_mul_level_add_two (θ : AdmissibleSequence) (n : ℕ) :
    2 * (θ.level n + 2) = (θ.p n : ℤ) := by
  obtain ⟨k, hk⟩ := θ.even n
  simp only [AdmissibleSequence.level, hk]
  omega

/-- For `θ_n = 1 + 1/(2n)` the level at the index `n + 2` is `n + 1`, here for every `n`. -/
theorem twoNSeq_level (n : ℕ) : twoNSeq.level (n + 2) = n + 1 := by
  have := two_mul_level_add_two twoNSeq (n + 2)
  simp only [twoNSeq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this ⊢
  omega

/-- The level grows strictly along the sequence. -/
theorem level_strictMono (θ : AdmissibleSequence) : StrictMono θ.level := by
  intro a b h
  have ha := two_mul_level_add_two θ a
  have hb := two_mul_level_add_two θ b
  have := θ.strictMono h
  omega

/-- The genus-2 dumbbell graph, loops `a` (edge 0) at vertex 0, `b` (edge 1) at vertex 1,
bridge `c` (edge 2); `inc v e` counts the ends of `e` at `v`. -/
def dumbbellInc : Fin 2 → Fin 3 → ℕ := ![![2, 0, 1], ![0, 2, 1]]

/-- A loop may carry an odd value (it is counted twice at its vertex): `(1,0,0) ∈ Λ`.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem loop_mem_admissible : ![1, 0, 0] ∈ admissibleEdgeFunctions dumbbellInc := by
  intro v; fin_cases v <;> simp [dumbbellInc, Fin.sum_univ_three]

/-- Non-instance: an odd bridge is not admissible: `(0,0,1) ∉ Λ`.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem bridge_notMem_admissible : ![0, 0, 1] ∉ admissibleEdgeFunctions dumbbellInc := by
  intro h
  have := h 0
  simp [dumbbellInc, Fin.sum_univ_three] at this

/-- Characterisation (the source's claim): `B ℤ^{E(G)} ⊆ Λ`, `B = lcm(b, 2)`.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem lcm_multiples_le {V E : Type*} [Fintype E] (inc : V → E → ℕ) (b : ℕ) :
    AddSubgroup.pi univ (fun _ : E => AddSubgroup.zmultiples (Nat.lcm b 2 : ℤ)) ≤
      admissibleEdgeFunctions inc := by
  intro w hw v
  refine Finset.even_sum _ fun e _ => (Even.mul_left ?_ _)
  obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.1 (hw e (mem_univ e))
  rw [hk]
  exact (even_iff_two_dvd.2 (Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_right b 2))).mul_right _

/-- `(2,0,0) ∈ Λ` for the dumbbell graph. -/
lemma two_mem_admissible : ![2, 0, 0] ∈ admissibleEdgeFunctions dumbbellInc := by
  intro v
  fin_cases v
  · simp [dumbbellInc, Fin.sum_univ_three]
    exact ⟨2, by norm_num⟩
  · simp [dumbbellInc, Fin.sum_univ_three]

/-- For `b = 2` (`B = 2`, not `2b = 4`): `(2,0,0)` is `0` in `Λ_B`.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem two_eq_zero_quotient :
    (QuotientAddGroup.mk ⟨![2, 0, 0], two_mem_admissible⟩ : AdmissibleEdgeQuotient dumbbellInc 2) =
      0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_pi]
  intro e _
  rw [Int.mem_zmultiples_iff]
  fin_cases e <;> decide

/-- `A_p = -e^{iπ/p}` is a primitive `2p`-th root of unity for even `p > 0`. -/
lemma neg_exp_isPrimitiveRoot {p : ℕ} (hp : 0 < p) (he : Even p) :
    IsPrimitiveRoot (-Complex.exp (Real.pi * Complex.I / p)) (2 * p) := by
  have hc : Nat.Coprime (p + 1) (2 * p) :=
    Nat.Coprime.mul_right (Nat.coprime_two_right.2 he.add_one)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  have := Complex.isPrimitiveRoot_exp_of_coprime (p + 1) (2 * p) (by omega) hc
  convert this using 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((p + 1 : ℕ) : ℂ) / ((2 * p : ℕ) : ℂ)) =
      Real.pi * Complex.I + Real.pi * Complex.I / p by push_cast; field_simp,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Characterisation: on the index set (`p` even, `σ` and `2p` coprime) the source's evaluation
point `A_p^σ` is a primitive `2p`-th root of unity.
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem evalPoint_isPrimitiveRoot {s : ℤ} {p : ℕ} (hp : 0 < p)
    (h : Even p ∧ Nat.Coprime s.natAbs (2 * p)) :
    IsPrimitiveRoot ((-Complex.exp (Real.pi * Complex.I / p)) ^ s) (2 * p) :=
  (neg_exp_isPrimitiveRoot hp h.1).zpow_of_gcd_eq_one s h.2

/-- For odd `σ` the index set is unbounded (it contains every `2^(N+1)`). -/
lemma neBot_index {s : ℤ} (hs : Odd s) :
    (atTop ⊓ 𝓟 {p : ℕ | Even p ∧ Nat.Coprime s.natAbs (2 * p)}).NeBot := by
  refine inf_principal_neBot_iff.2 fun U hU => ?_
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hU
  refine ⟨2 ^ (N + 1), hN _ ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right two_pos (Nat.le_succ N))), ⟨2 ^ N, by ring⟩, ?_⟩
  rw [← pow_succ']
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Int.natAbs_odd.2 hs))

/-- `Λ_σ` only sees even `p`: a trace sequence `1` at even `p` and `0` at odd `p` has `Λ_σ = 1`.
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem asymptoticTrace_even_indicator {M : Type*} [TopologicalSpace M] (L : FramedLink M)
    {s : ℤ} (hs : Odd s) :
    asymptoticTrace (fun p _ => if Even p then 1 else 0) s L = 1 := by
  have := neBot_index hs
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [mem_inf_of_left (Ici_mem_atTop 1), mem_inf_of_right (mem_principal_self _)]
    with p hp1 hp
  have hprim := evalPoint_isPrimitiveRoot (s := s) (Nat.lt_of_lt_of_le one_pos hp1) hp
  have h0 : (cyclotomic (2 * p) ℚ).eval₂ (algebraMap ℚ ℂ)
      ((-Complex.exp (Real.pi * Complex.I / p)) ^ s) = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact (hprim.isRoot_cyclotomic (by simp only [mem_Ici] at hp1; omega)).eq_zero
  rw [dif_pos h0, if_pos hp.1, map_one]

/-- Characterisation: `Λ_σ` depends only on the traces at even `p`.
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem asymptoticTrace_congr_even {M : Type*} [TopologicalSpace M]
    (tr tr' : (p : ℕ) → FramedLink M → AdjoinRoot (cyclotomic (2 * p) ℚ)) (s : ℤ)
    (L : FramedLink M) (h : ∀ p, Even p → tr p L = tr' p L) :
    asymptoticTrace tr s L = asymptoticTrace tr' s L := by
  unfold asymptoticTrace limUnder
  congr 1
  refine Filter.map_congr (Filter.eventually_of_mem (mem_inf_of_right (mem_principal_self _))
    fun p hp => ?_)
  dsimp only
  rw [h p hp.1]

/-- On the index set, eventually `p > 0` and `A_p^σ` is a root of `φ_{2p}`. -/
lemma eventually_eval_evalPoint (s : ℤ) :
    ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p ∧ Nat.Coprime s.natAbs (2 * p)},
      0 < p ∧ Even p ∧ (cyclotomic (2 * p) ℚ).eval₂ (algebraMap ℚ ℂ)
        ((-Complex.exp (Real.pi * Complex.I / p)) ^ s) = 0 := by
  filter_upwards [mem_inf_of_left (Ici_mem_atTop 1), mem_inf_of_right (mem_principal_self _)]
    with p hp1 hp
  have hprim := evalPoint_isPrimitiveRoot (s := s) (Nat.lt_of_lt_of_le one_pos hp1) hp
  refine ⟨Nat.lt_of_lt_of_le one_pos hp1, hp.1, ?_⟩
  rw [eval₂_eq_eval_map, map_cyclotomic]
  exact (hprim.isRoot_cyclotomic (by simp only [mem_Ici] at hp1; omega)).eq_zero

/-- The evaluation point: `Λ_σ(A) = lim_p (-e^{iπ/p})^σ = -1` for odd `σ` (the minus sign of
`A_p = -e^{iπ/p}` is seen here).
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem asymptoticTrace_root {M : Type*} [TopologicalSpace M] (L : FramedLink M) {s : ℤ}
    (hs : Odd s) :
    asymptoticTrace (fun p _ => AdjoinRoot.root (cyclotomic (2 * p) ℚ)) s L = -1 := by
  have := neBot_index hs
  have h0 : Tendsto (fun p : ℕ => (Real.pi : ℂ) * Complex.I / (p : ℂ)) atTop (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat Real.pi)).mul_const Complex.I
    rw [Complex.ofReal_zero, zero_mul] at h
    refine h.congr fun p => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have h1 : Tendsto (fun p : ℕ => -Complex.exp (Real.pi * Complex.I / p)) atTop (𝓝 (-1)) := by
    simpa using ((Complex.continuous_exp.tendsto 0).comp h0).neg
  have hlim := h1.zpow₀ s (Or.inl (by norm_num))
  rw [hs.neg_one_zpow] at hlim
  refine Tendsto.limUnder_eq ((hlim.mono_left inf_le_left).congr' ?_)
  filter_upwards [eventually_eval_evalPoint s] with p hp
  rw [dif_pos hp.2.2, AdjoinRoot.lift_root]

/-- The exponent `σ`: `tr_p = ±A^{p/2}` (sign `+` iff `4 ∣ p`) has `Λ_σ = i^σ` for odd `σ`, so
`Λ_1 ≠ Λ_3`.
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem asymptoticTrace_halfPow {M : Type*} [TopologicalSpace M] (L : FramedLink M) {s : ℤ}
    (hs : Odd s) :
    asymptoticTrace (fun p _ => (if 4 ∣ p then 1 else -1) *
      AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (p / 2)) s L = Complex.I ^ s := by
  have := neBot_index hs
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_eval_evalPoint s] with p hp
  obtain ⟨hp0, ⟨m, rfl⟩, h⟩ := hp
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have key : ((-Complex.exp (Real.pi * Complex.I / ((m + m : ℕ) : ℂ))) ^ s) ^ m =
      ((-1) ^ m * Complex.I) ^ s := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm s, zpow_mul, zpow_natCast, neg_pow,
      ← Complex.exp_nat_mul, show (m : ℂ) * (Real.pi * Complex.I / ((m + m : ℕ) : ℂ)) =
        Real.pi / 2 * Complex.I by push_cast; field_simp; ring, Complex.exp_pi_div_two_mul_I]
  rw [dif_pos h, map_mul, map_pow, AdjoinRoot.lift_root, apply_ite (AdjoinRoot.lift _ _ h),
    map_one, map_neg, map_one, show (m + m) / 2 = m by omega, key, mul_zpow]
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow, one_zpow, one_mul, if_pos (by obtain ⟨k, rfl⟩ := he; omega),
      one_mul]
  · rw [ho.neg_one_pow, hs.neg_one_zpow, if_neg (by obtain ⟨k, rfl⟩ := ho; omega)]
    ring

/-- The genus is determined by the presentation (`2g + 1` components).
Catalogue: qt-con-surgery-presentation-of-g-s-1-by-borromean-rings. -/
theorem isSurfaceCirclePresentation_genus_unique {L : FramedLink (ℝ × ℝ × ℝ)} {g g' : ℕ}
    (h : L.IsSurfaceCirclePresentation g) (h' : L.IsSurfaceCirclePresentation g') : g = g' := by
  have := h.1.symm.trans h'.1; omega

/-- Non-instance: the empty link presents no `Σ_g × S¹` (`S³` has no surgery curve).
Catalogue: qt-con-surgery-presentation-of-g-s-1-by-borromean-rings. -/
theorem not_isSurfaceCirclePresentation_empty (g : ℕ) :
    ¬ (FramedLink.empty (ℝ × ℝ × ℝ)).IsSurfaceCirclePresentation g := by
  rintro ⟨h, -⟩
  simp [FramedLink.empty] at h

section Suspension

variable {F : Type*} [TopologicalSpace F] (b : C(Circle × I × I, F))
  (hb : ∀ t, Function.Injective fun y => b (t, y))

/-- `γ̂` lies over the identity of `S¹`: `t ↦ (γ(t), t)`, not `t ↦ (γ(t), t⁻¹)`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem suspension_snd (x : Circle × I × I) : ((FramedLink.suspension b hb).toFun () x).2 = x.1 :=
  rfl

/-- The `Σ`-coordinate of `γ̂` is the band `b`, whose core is `γ`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem suspension_fst (x : Circle × I × I) : ((FramedLink.suspension b hb).toFun () x).1 = b x :=
  rfl

/-- The middle of the unit interval. -/
def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `γ̂` is a knot: it has one component. -/
theorem card_suspension : Fintype.card (FramedLink.suspension b hb).ι = 1 :=
  rfl

/-- `γ̂` is the image of `t ↦ (γ(t), t)`, where the loop `γ` is the core of the band `b`. -/
theorem coreSet_suspension :
    (FramedLink.suspension b hb).coreSet = Set.range fun θ : Circle => (b (θ, mid, mid), θ) := by
  ext x
  constructor
  · rintro ⟨-, θ, rfl⟩
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨(), θ, rfl⟩

/-- The core of `γ̂` is an embedded circle, whether the loop `γ` crosses itself or not: the
circle coordinate tells its points apart. -/
theorem core_suspension_injective :
    Function.Injective ((FramedLink.suspension b hb).core ()) := fun _ _ h =>
  congrArg Prod.snd h

/-- A family that is constant is no family of bands: its slices are not injective, so that it
has no suspension. -/
theorem not_injective_const_slice (p : F) :
    ¬ ∀ t : Circle, Function.Injective fun y : I × I =>
      ContinuousMap.const (Circle × I × I) p (t, y) := fun h =>
  zero_ne_one (α := I) (congrArg Prod.fst (h 1 (a₁ := (0, 0)) (a₂ := (1, 0)) rfl))

/-- A link whose ribbon is empty is isotopic to the empty link. -/
lemma isotopic_of_ribbon_eq {X : Type*} [TopologicalSpace X] {L L' : FramedLink X}
    (h : L.ribbon = L'.ribbon) : L.Isotopic L' :=
  ⟨ContinuousMap.id X, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl X, rfl⟩, by
    rw [h]; exact Set.image_id _⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓕 : ModelWithCorners ℝ E H} [ChartedSpace H F] [IsManifold 𝓕 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓕.prod (𝓡 1)) (F × Circle))
  (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)

/-- Colour `1` is the trivial colour: `(γ̂, 1) = ∅`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem coloredSuspension_one : coloredSuspension o R A b hb 1 =
    Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty (F × Circle))) 1) := by
  have hs : (1 : R[X]).support = {0} := by rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero]
  simp only [coloredSuspension, threadComponents, PNat.one_coe, Nat.sub_self,
    Nat.cast_zero, Polynomial.Chebyshev.S_zero, hs, Fintype.piFinset_singleton (fun _ => 0),
    Finset.sum_singleton, Polynomial.coeff_one_zero, Finset.prod_const_one, one_smul]
  congr 2
  refine Quot.sound (isotopic_of_ribbon_eq ?_)
  ext x
  simp only [FramedLink.ribbon, mem_ofPred_eq, FramedLink.cable, FramedLink.empty]
  constructor
  · rintro ⟨⟨_, j⟩, -⟩; exact absurd j.2 (by simp)
  · rintro ⟨k, -⟩; exact k.elim

/-- Colour `2` is the usual colour: `(γ̂, 2) = [γ̂]`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem coloredSuspension_two : coloredSuspension o R A b hb 2 =
    Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.suspension b hb)) 1) := by
  have h2 : ((2 : ℕ+) : ℕ) - 1 = 1 := rfl
  simp only [coloredSuspension, threadComponents, h2, Nat.cast_one,
    Polynomial.Chebyshev.S_one, Polynomial.support_X, Fintype.piFinset_singleton (fun _ => 1),
    Finset.sum_singleton,
    Polynomial.coeff_X_one, Finset.prod_const_one, one_smul]
  congr 2
  refine Quot.sound (isotopic_of_ribbon_eq ?_)
  have hpc : ∀ y : Circle × I × I, FramedLink.parallelCopy 1 0 y = y := by
    rintro ⟨θ, s, u⟩
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    simp [FramedLink.parallelCopy]; norm_num
  ext x
  simp only [FramedLink.ribbon, mem_ofPred_eq, FramedLink.cable]
  constructor
  · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨k, θ, s, by simp only [ContinuousMap.comp_apply, hpc]⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨⟨k, 0⟩, θ, s, by simp only [ContinuousMap.comp_apply, hpc]⟩

/-- Colour `3` is the threading by `S_2 = z² - 1`, the Chebyshev polynomial of the second kind:
`(γ̂, 3) = [γ̂ doubled] - [∅]`, the `2`-cable of `γ̂` minus the empty link. (The polynomial of the
first kind, `T_2 = z² - 2`, would subtract the empty link twice.)
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem coloredSuspension_three : coloredSuspension o R A b hb 3 =
    Submodule.Quotient.mk (Finsupp.single (Quot.mk _
        ((FramedLink.suspension b hb).cable fun _ => 2)) 1) -
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty (F × Circle))) 1) := by
  classical
  have hS : Polynomial.Chebyshev.S R ((((3 : ℕ+) : ℕ) - 1 : ℕ) : ℤ) =
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X ^ 0 := by
    rw [show ((((3 : ℕ+) : ℕ) - 1 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.S_two]
    simp [sub_eq_add_neg]
  have hsupp : (Polynomial.C (1 : R) * Polynomial.X ^ 2 +
      Polynomial.C (-1) * Polynomial.X ^ 0).support = {2, 0} :=
    Polynomial.support_binomial (by norm_num) one_ne_zero (neg_ne_zero.2 one_ne_zero)
  have hpi : Fintype.piFinset
      (fun _ : (FramedLink.suspension b hb).ι => ({2, 0} : Finset ℕ)) =
        {fun _ => 2, fun _ => 0} := by
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases h () with h | h
      · exact Or.inl (funext fun u => by cases u; exact h)
      · exact Or.inr (funext fun u => by cases u; exact h)
    · rintro (rfl | rfl) _ <;> simp
  have hne : (fun _ : (FramedLink.suspension b hb).ι => (2 : ℕ)) ≠ fun _ => 0 := fun h => by
    have := congrFun h ()
    simp at this
  have hempty : Quot.mk FramedLink.Isotopic ((FramedLink.suspension b hb).cable fun _ => 0) =
      Quot.mk _ (FramedLink.empty (F × Circle)) := by
    refine Quot.sound (isotopic_of_ribbon_eq ?_)
    ext x
    simp only [FramedLink.ribbon, mem_ofPred_eq, FramedLink.cable, FramedLink.empty]
    constructor
    · rintro ⟨⟨_, j⟩, -⟩
      exact absurd j.2 (by simp)
    · rintro ⟨k, -⟩
      exact k.elim
  simp only [coloredSuspension, threadComponents]
  rw [hS, hsupp, hpi, Finset.sum_pair hne, hempty]
  change (∏ _k : Unit, _) • _ + (∏ _k : Unit, _) • _ = _
  simp [sub_eq_add_neg, add_comm, Polynomial.coeff_one]

end Suspension

section ThreeTorus

open ThreeTorusLoop

attribute [local instance] ThreeTorusLoop.instFactFinrankTorus

/-- On the closed torus `T² = S¹ × S¹`, with `T² × S¹` oriented as a Lie group: the band
`b(θ, s, u) = (θ e^{is}, e^{iu})` about a translate of the loop `θ ↦ (θ, 1)`. At the angle `θ` and
the centre `(½, ½)` of the square, `γ̂` passes through `((θ e^{i/2}, e^{i/2}), θ)`: its last
coordinate runs once around the circle.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem suspension_band_core (θ : Circle) :
    (FramedLink.suspension band band_injective).toFun () (θ, mid, mid) =
      ((θ * Circle.exp (1 / 2), Circle.exp (1 / 2)), θ) := by
  simp [FramedLink.suspension, band, mid]

/-- The augmentation `[L] ↦ 1` over `ZMod 3` at `A = -1` reads the coloured knot `(γ̂, n)` of the
torus loop as `S_{n-1}(1)`: colour `n` threads `γ̂` by the Chebyshev polynomial `S_{n-1}`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem augmentation_coloredSuspension (n : ℕ+) :
    augmentation (coloredSuspension orientation (ZMod 3) (-1) band band_injective n) =
      (Polynomial.Chebyshev.S (ZMod 3) (((n : ℕ) - 1 : ℕ) : ℤ)).eval 1 := by
  classical
  simp only [Kauffman.coloredSuspension,
    Kauffman.threadComponents, map_sum, map_smul, augmentation, Submodule.liftQ_apply,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one]
  rw [← Finset.prod_univ_sum]
  simp only [Finset.prod_const]
  rw [show (Finset.univ : Finset (FramedLink.suspension band band_injective).ι).card = 1 from rfl,
    pow_one]

/-- The values `1, 1, 0, -1` of the coloured knots `(γ̂, 1), …, (γ̂, 4)` of the torus loop under
the augmentation: `S_0(1) = 1`, `S_1(1) = 1`, `S_2(1) = 0`, `S_3(1) = -1`. A colouring by
`z^{n-1}` would give `1` throughout, the unshifted `S_n` would give `1, 0, -1, -1`, and the
polynomials `T_{n-1}` of the first kind (`T_0 = 2`) would give `-1, 1, -1, 1`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem augmentation_coloredSuspension_values :
    augmentation (coloredSuspension orientation (ZMod 3) (-1) band band_injective 1) = 1 ∧
      augmentation (coloredSuspension orientation (ZMod 3) (-1) band band_injective 2) = 1 ∧
      augmentation (coloredSuspension orientation (ZMod 3) (-1) band band_injective 3) = 0 ∧
      augmentation (coloredSuspension orientation (ZMod 3) (-1) band band_injective 4) = -1 := by
  simp only [augmentation_coloredSuspension]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [show (((3 : ℕ+) : ℕ) - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat, Polynomial.Chebyshev.S_two]
    simp
  · rw [show (((4 : ℕ+) : ℕ) - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat,
      show ((3 : ℤ)) = 1 + 2 by norm_num, Polynomial.Chebyshev.S_add_two]
    simp [Polynomial.Chebyshev.S_two]

/-- On the closed torus the colours are different skeins: `(γ̂, 2) = [γ̂]` differs from `(γ̂, 3)`
and from `(γ̂, 4)`.
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem coloredSuspension_band_ne :
    coloredSuspension orientation (ZMod 3) (-1) band band_injective 2 ≠
        coloredSuspension orientation (ZMod 3) (-1) band band_injective 3 ∧
      coloredSuspension orientation (ZMod 3) (-1) band band_injective 2 ≠
        coloredSuspension orientation (ZMod 3) (-1) band band_injective 4 := by
  obtain ⟨-, h2, h3, h4⟩ := augmentation_coloredSuspension_values
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg augmentation h
    rw [h2, h3] at this
    exact one_ne_zero this
  · have := congrArg augmentation h
    rw [h2, h4] at this
    exact absurd this (by decide)

end ThreeTorus

section FigureEight

/-- The point `i` of the circle. -/
def circleI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The complex number of the point `i` of the circle. -/
theorem coe_circleI : (circleI : ℂ) = Complex.I :=
  rfl

/-- The complex number of the point `-i` of the circle. -/
theorem coe_neg_circleI : ((-circleI : Circle) : ℂ) = -Complex.I :=
  rfl

/-- The points `i` and `-i` of the circle are different. -/
theorem circleI_ne_neg : circleI ≠ -circleI := fun h => by
  have h1 : (circleI : ℂ) = ((-circleI : Circle) : ℂ) := by rw [← h]
  rw [coe_circleI, coe_neg_circleI] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.neg_im, Complex.I_im] at h2
  norm_num at h2

/-- A band around the figure-eight loop `θ ↦ (Re θ, Im θ²)` of the plane: the unit square,
carried along the loop by translation. -/
def figureEightBand : C(Circle × I × I, ℝ × ℝ) :=
  ⟨fun x => ((x.1 : ℂ).re + (x.2.1 : ℝ), ((x.1 : ℂ) ^ 2).im + (x.2.2 : ℝ)), by fun_prop⟩

/-- The formula of the figure-eight band. -/
theorem figureEightBand_apply (θ : Circle) (s u : I) :
    figureEightBand (θ, s, u) = ((θ : ℂ).re + (s : ℝ), ((θ : ℂ) ^ 2).im + (u : ℝ)) :=
  rfl

/-- At each time the square of the figure-eight band is embedded. -/
theorem figureEightBand_slice_injective (t : Circle) :
    Function.Injective fun y : I × I => figureEightBand (t, y) := by
  rintro ⟨s, u⟩ ⟨s', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext (add_left_cancel h1)) (Subtype.ext (add_left_cancel h2))

/-- At the time `i` the figure-eight band lies over the unit square. -/
theorem figureEightBand_circleI (s u : I) :
    figureEightBand (circleI, s, u) = ((s : ℝ), (u : ℝ)) := by
  rw [figureEightBand_apply, coe_circleI, Complex.I_re, Complex.I_sq, Complex.neg_im,
    Complex.one_im, neg_zero, zero_add, zero_add]

/-- The figure-eight loop crosses itself: at the time `-i` the band lies over the unit square
again. -/
theorem figureEightBand_neg_circleI (s u : I) :
    figureEightBand (-circleI, s, u) = ((s : ℝ), (u : ℝ)) := by
  rw [figureEightBand_apply, coe_neg_circleI, neg_sq, Complex.neg_re, Complex.I_re, Complex.I_sq,
    Complex.neg_im, Complex.one_im, neg_zero, zero_add, zero_add]

/-- The knot `γ̂` of the figure-eight loop, in the plane times the circle. -/
def figureEightKnot : FramedLink ((ℝ × ℝ) × Circle) :=
  FramedLink.suspension figureEightBand figureEightBand_slice_injective

/-- At the time `i` the knot of the figure-eight loop passes over the crossing `(1/2, 1/2)`, in
the fibre over `i`. -/
theorem figureEightKnot_core_I :
    figureEightKnot.core () circleI = (((1 / 2 : ℝ), (1 / 2 : ℝ)), circleI) := by
  change (figureEightBand (circleI, mid, mid), circleI) = _
  rw [figureEightBand_circleI]
  rfl

/-- At the time `-i` it passes over the crossing again, in the fibre over `-i`. -/
theorem figureEightKnot_core_neg_I :
    figureEightKnot.core () (-circleI) = (((1 / 2 : ℝ), (1 / 2 : ℝ)), -circleI) := by
  change (figureEightBand (-circleI, mid, mid), -circleI) = _
  rw [figureEightBand_neg_circleI]
  rfl

/-- So the two branches of the figure-eight are apart in the knot: `γ̂` is embedded although
`γ` is not. -/
theorem figureEightKnot_core_ne :
    figureEightKnot.core () circleI ≠ figureEightKnot.core () (-circleI) := fun h =>
  circleI_ne_neg (core_suspension_injective figureEightBand figureEightBand_slice_injective h)

end FigureEight

end WRT.AsymptoticSanity
variable {r : ℕ} [r.AtLeastTwo]
