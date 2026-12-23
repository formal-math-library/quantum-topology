import Canon.Skein.WRT.Asymptotic

noncomputable section

namespace WRT.AsymptoticRootTraceProbe

open Filter Polynomial Topology WRT
open scoped Manifold

/-- `A_p = -e^{iπ/p}` is a primitive `2p`-th root of unity for even `p > 0`. -/
theorem neg_exp_isPrimitiveRoot {p : ℕ} (hp : 0 < p) (he : Even p) :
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

/-- On the index set (`p` even, `σ` and `2p` coprime), for `p > 0`, the evaluation point `A_p^σ` is
a primitive `2p`-th root of unity. -/
theorem evalPoint_isPrimitiveRoot {s : ℤ} {p : ℕ} (hp : 0 < p)
    (h : Even p ∧ Nat.Coprime s.natAbs (2 * p)) :
    IsPrimitiveRoot ((-Complex.exp (Real.pi * Complex.I / p)) ^ s) (2 * p) :=
  (neg_exp_isPrimitiveRoot hp h.1).zpow_of_gcd_eq_one s h.2

/-- For odd `σ` the index set of the limit is unbounded (it contains every `2^(N+1)`). -/
theorem neBot_index {s : ℤ} (hs : Odd s) :
    (atTop ⊓ 𝓟 {p : ℕ | Even p ∧ Nat.Coprime s.natAbs (2 * p)}).NeBot := by
  refine inf_principal_neBot_iff.2 fun U hU => ?_
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hU
  refine ⟨2 ^ (N + 1), hN _ ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right two_pos (Nat.le_succ N))), ⟨2 ^ N, by ring⟩, ?_⟩
  rw [← pow_succ']
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Int.natAbs_odd.2 hs))

/-- On the index set, eventually `p > 0` and `A_p^σ` is a root of `φ_{2p}`. -/
theorem eventually_eval_evalPoint (s : ℤ) :
    ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p ∧ Nat.Coprime s.natAbs (2 * p)},
      0 < p ∧ Even p ∧ (cyclotomic (2 * p) ℚ).eval₂ (algebraMap ℚ ℂ)
        ((-Complex.exp (Real.pi * Complex.I / p)) ^ s) = 0 := by
  filter_upwards [mem_inf_of_left (Ici_mem_atTop 1), mem_inf_of_right (mem_principal_self _)]
    with p hp1 hp
  have hprim := evalPoint_isPrimitiveRoot (s := s) (Nat.lt_of_lt_of_le one_pos hp1) hp
  refine ⟨Nat.lt_of_lt_of_le one_pos hp1, hp.1, ?_⟩
  rw [eval₂_eq_eval_map, map_cyclotomic]
  exact (hprim.isRoot_cyclotomic (by simp only [Set.mem_Ici] at hp1; omega)).eq_zero

/-- The family `tr_p(L) = A` on links in `ℝ³` has `Λ_1(∅) = lim_p (-e^{iπ/p}) = -1`.
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem asymptoticTrace_rootFamily :
    asymptoticTrace
      (fun p (_ : FramedLink (ℝ × ℝ × ℝ)) => AdjoinRoot.root (cyclotomic (2 * p) ℚ)) 1
      (FramedLink.empty (ℝ × ℝ × ℝ)) = -1 := by
  have := neBot_index (s := 1) odd_one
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
  have hlim := h1.zpow₀ 1 (Or.inl (by norm_num))
  rw [odd_one.neg_one_zpow] at hlim
  refine Tendsto.limUnder_eq ((hlim.mono_left inf_le_left).congr' ?_)
  filter_upwards [eventually_eval_evalPoint 1] with p hp
  rw [dif_pos hp.2.2, AdjoinRoot.lift_root]

/-- For contrast: the constant family `1` has `Λ_σ(L) = 1` for every odd `σ` and every link.
Catalogue: qt-con-asymptotic-trace-functional. -/
theorem asymptoticTrace_one {s : ℤ} (hs : Odd s) (L : FramedLink (ℝ × ℝ × ℝ)) :
    asymptoticTrace (fun p (_ : FramedLink (ℝ × ℝ × ℝ)) => (1 : AdjoinRoot (cyclotomic (2 * p) ℚ)))
      s L = 1 := by
  have := neBot_index hs
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_eval_evalPoint s] with p hp
  rw [dif_pos hp.2.2, map_one]

end WRT.AsymptoticRootTraceProbe
