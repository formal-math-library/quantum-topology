/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.BraidWinding
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem

/-!
# The exponent sum of the braid of a root system

The exponent sum of the braid of the small loops is the winding number of the product of the
differences of the roots over the ordered pairs, so `N` times it is the sum of their orders.

## Main results

* `SkeinStructure.PlaneCurve.logChange_prod_sub`: the winding number of a loop of points.
* `SkeinStructure.PlaneCurve.RootSystem.HasBraid.exponentSum_mul_eq`: the sum of the orders.
-/

open scoped ContDiff Topology
open Filter Metric Set Braid Real

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {m n : ℕ}

/-- A homotopy of configurations whose ends are renumbered does not change the winding number of
the product of the differences. -/
theorem logChange_prod_pairDiff_congr {R Z : ℝ → Fin (m + 1) → ℝ → ℝ}
    {τ : Equiv.Perm (Fin (m + 1))} (hR : ∀ a, Continuous fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ a b, R u a θ = R u b θ → Z u a θ = Z u b θ → a = b)
    (hτR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a, R u a (2 * π) = R u (τ a) 0)
    (hτZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a, Z u a (2 * π) = Z u (τ a) 0) :
    Complex.logChange (fun s : unitInterval => ∏ p ∈ Finset.univ.offDiag,
        pairDiff (fun c => R 0 c (2 * π * s)) (fun c => Z 0 c (2 * π * s)) p.1 p.2) =
      Complex.logChange (fun s : unitInterval => ∏ p ∈ Finset.univ.offDiag,
        pairDiff (fun c => R 1 c (2 * π * s)) (fun c => Z 1 c (2 * π * s)) p.1 p.2) := by
  set G : unitInterval × unitInterval → ℂ := fun q => ∏ p ∈ Finset.univ.offDiag,
    pairDiff (fun c => R q.2 c (2 * π * q.1)) (fun c => Z q.2 c (2 * π * q.1)) p.1 p.2 with hG
  have hc : Continuous G := by
    refine continuous_finsetProd _ fun p _ => ?_
    have hq : Continuous fun q : unitInterval × unitInterval => ((q.2 : ℝ), 2 * π * (q.1 : ℝ)) := by
      fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((((hZ p.1).comp hq).sub ((hZ p.2).comp hq)).prodMk
        (((hR p.1).comp hq).sub ((hR p.2).comp hq)))
  have h0 : ∀ q, G q ≠ 0 := fun q => Finset.prod_ne_zero_iff.2 fun p hp h =>
    (Finset.mem_offDiag.1 hp).2.2 (hinj q.2 q.2.2 _ _ _ (sub_eq_zero.1 (congrArg Complex.im h))
      (sub_eq_zero.1 (congrArg Complex.re h)))
  have hloop : ∀ u, G (1, u) = G (0, u) := fun u => by
    refine Finset.prod_equiv (τ.prodCongr τ) (fun p => by simp) fun p _ => ?_
    simp [pairDiff, hτR _ u.2, hτZ _ u.2]
  have h := Complex.logChange_boundary hc h0
  simp only [hloop] at h
  simpa [hG] using add_right_cancel (h.trans (add_comm _ _))

/-- **The winding number of the differences of a loop of points** is the exponent sum of its
braid. -/
theorem logChange_prod_sub {π₀ : Equiv.Perm (Fin (m + 1))} {Y : Fin (m + 1) → ℝ → ℂ}
    {β : BraidGroup (m + 1)} (hY : IsPlaneLoop π₀ Y) (h : HasPlaneBraid π₀ Y β) :
    Complex.logChange (fun s : unitInterval => ∏ p ∈ Finset.univ.offDiag,
        (Y p.1 (2 * π * s) - Y p.2 (2 * π * s))) =
      ((Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
  obtain ⟨e, w, r, z, hh, hread, hconj⟩ := h
  have hrz := hh.isConfLoop_right
  obtain ⟨R, Z, hR, hZ, hRZ, hR0, hZ0, hR1, hZ1⟩ := hh
  have hend : ∀ {r z : Fin (m + 1) → ℝ → ℝ}, IsConfLoop π₀ r z → ∀ a,
      r a (2 * π) = r (π₀ a) 0 ∧ z a (2 * π) = z (π₀ a) 0 := fun hl a => by
    have h1 := hl.shift_r a 0
    have h2 := hl.shift_z a 0
    rw [zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hwind := logChange_prod_pairDiff (τ := π₀)
    (fun a => (hrz.contDiff_r a).continuous.continuousOn)
    (fun a => (hrz.contDiff_z a).continuous.continuousOn)
    (fun θ _ a b hab => not_and_or.1 fun h => hab (hrz.inj θ a b h.1 h.2))
    (fun a => (hend hrz a).1) (fun a => (hend hrz a).2) hread.holonomy
  have hexp : BraidGroup.exponentSum (m + 1) β =
      BraidGroup.exponentSum (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w)) := by
    obtain ⟨c, hc⟩ := isConj_iff.1 hconj
    rw [← hc, BraidGroup.exponentSum_conj]
  have hfirst := logChange_prod_pairDiff_congr (fun a => (hR a).continuous)
    (fun a => (hZ a).continuous) (fun u hu => (hRZ u hu).inj)
    (fun u hu a => (hend (hRZ u hu) a).1) fun u hu a => (hend (hRZ u hu) a).2
  rw [hR0, hZ0, hR1, hZ1] at hfirst
  rw [hexp, ← hwind, ← hfirst]
  symm
  -- from the radii `exp (im y)` to the imaginary parts
  have hYc : ∀ a, Continuous fun p : ℝ × ℝ => Y a p.2 := fun a =>
    (hY.contDiff a).continuous.comp continuous_snd
  have hYend : ∀ a, Y a (2 * π) = Y (π₀ a) 0 := fun a => by
    have h1 := hY.shift a 0
    rwa [zero_add] at h1
  have hsecond := logChange_prod_pairDiff_congr (τ := π₀)
    (R := fun u a θ => (1 - u) * Real.exp (Y a θ).im + u * (Y a θ).im)
    (Z := fun _ a θ => (Y a θ).re)
    (fun a => ((continuous_const.sub continuous_fst).mul
      (Real.continuous_exp.comp (Complex.continuous_im.comp (hYc a)))).add
      (continuous_fst.mul (Complex.continuous_im.comp (hYc a))))
    (fun a => Complex.continuous_re.comp (hYc a))
    (fun u hu θ a b hr hz => hY.injective θ a b (Complex.ext hz ?_))
    (fun u _ a => by simp only [hYend]) fun u _ a => by simp only [hYend]
  · simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hsecond
    refine hsecond.trans (congrArg Complex.logChange (funext fun s =>
      Finset.prod_congr rfl fun p _ => ?_))
    exact Complex.ext (by simp [pairDiff]) (by simp [pairDiff])
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      · have hmono := Real.exp_lt_exp.2 hlt
        rcases hu.1.lt_or_eq with h0 | rfl
        · nlinarith [mul_lt_mul_of_pos_left hlt h0,
            mul_le_mul_of_nonneg_left hmono.le (sub_nonneg.2 hu.2)]
        · simp at hr
          exact hne hr

namespace RootSystem

variable {S : RootSystem n}

/-- **`N` times the exponent sum of the braid** is the sum of the orders of the differences of
the roots over the ordered pairs. -/
theorem HasBraid.exponentSum_mul_eq {β : BraidGroup n} (h : S.HasBraid β) :
    (S.N : ℤ) * Multiplicative.toAdd (BraidGroup.exponentSum n β) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        (analyticOrderNatAt (fun T => S.root i T - S.root j T) 0 : ℤ) := by
  classical
  rcases n with _ | m
  · obtain ⟨_, -, w, _, _, _, -, hw⟩ := Eventually.exists h
    obtain ⟨c, hc⟩ := isConj_iff.1 hw
    rcases w with _ | ⟨a, -⟩
    · rw [← hc, BraidGroup.exponentSum_conj, BraidGroup.toAdd_exponentSum_mk]
      simp
    · exact a.1.elim0
  set s₂ : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.offDiag
  set d : Fin (m + 1) × Fin (m + 1) → ℂ → ℂ := fun p T => S.root p.1 T - S.root p.2 T with hd
  set k : Fin (m + 1) × Fin (m + 1) → ℕ := fun p => analyticOrderNatAt (d p) 0
  have hfac : ∀ p : Fin (m + 1) × Fin (m + 1), ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      (p ∈ s₂ → ∀ᶠ T in 𝓝 0, d p T = T ^ k p * g T) := fun p => by
    by_cases hp : p ∈ s₂
    · have han : AnalyticAt ℂ (d p) 0 := (S.analyticAt _).sub (S.analyticAt _)
      have htop : analyticOrderAt (d p) 0 ≠ ⊤ := fun h' => by
        obtain ⟨T, h1, h2⟩ := (((analyticOrderAt_eq_top.1 h').filter_mono
          (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and
            (S.distinct _ _ (Finset.mem_offDiag.1 hp).2.2)).exists
        exact h2 (sub_eq_zero.1 h1)
      obtain ⟨g, hg, hg0, heq⟩ := han.analyticOrderAt_eq_natCast.1
        (Nat.cast_analyticOrderNatAt htop).symm
      simp only [sub_zero, smul_eq_mul] at heq
      exact ⟨g, hg, hg0, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h' => absurd h' hp⟩
  choose g hg hg0 hgeq using hfac
  set G : ℂ → ℂ := fun T => ∏ p ∈ s₂, g p T with hGdef
  have hG0 : G 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => hg0 p
  have hGc : ∀ᶠ T in 𝓝 0, ContinuousAt G T :=
    ((eventually_all_finset s₂).2 fun p _ => (hg p).eventually_analyticAt).mono fun T hT =>
      tendsto_finsetProd _ fun p hp => (hT p hp).continuousAt
  have hquot : ContinuousAt (fun T => G T / G 0) 0 := hGc.self_of_nhds.div_const _
  have hslit : ∀ᶠ T in 𝓝 0, G T / G 0 ∈ Complex.slitPlane :=
    hquot.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hG0]))
  have hsmall : ∀ᶠ T in 𝓝 0, ‖Complex.log (G T / G 0)‖ < π / S.N := by
    have hl : ContinuousAt (fun T => ‖Complex.log (G T / G 0)‖) 0 :=
      (hquot.clog (by simp [hG0])).norm
    exact hl.eventually_lt continuousAt_const (by
      simpa [hG0] using div_pos Real.pi_pos (Nat.cast_pos.2 S.N_pos))
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1
    (((eventually_all_finset s₂).2 fun p hp => hgeq p hp).and (hGc.and (hslit.and hsmall)))
  obtain ⟨δ', hrad⟩ := S.exists_isRadius
  obtain ⟨r, hr, hr0, hrδ⟩ := (h.and (Ioo_mem_nhdsGT (lt_min hδ hrad.pos))).exists
  rw [lt_min_iff] at hrδ
  set T : unitInterval → ℂ := fun s => S.param r (2 * π * s) with hT
  have hTmem : ∀ s, T s ∈ ball (0 : ℂ) δ := fun s =>
    mem_ball_zero_iff.2 (by rw [hT, norm_param, abs_of_pos hr0]; exact hrδ.1)
  have hTc : Continuous T := by simp only [hT, param]; fun_prop
  set K : ℕ := ∑ p ∈ s₂, k p
  set f : unitInterval → ℂ := fun s => K * ((Real.log r : ℂ) + (2 * π * s : ℝ) / S.N * Complex.I) +
    (Complex.log (G 0) + Complex.log (G (T s) / G 0)) with hfdef
  have hfc : Continuous f := by
    refine (continuous_const.mul (continuous_const.add ((Continuous.div_const ?_ _).mul
      continuous_const))).add (continuous_const.add ?_)
    · fun_prop
    refine Continuous.clog (continuous_iff_continuousAt.2 fun s => ?_)
      fun s => (hball _ (hTmem s)).2.2.1
    exact (((hball _ (hTmem s)).2.1).comp hTc.continuousAt).div_const _
  have hlog := logChange_prod_sub (S.isPlaneLoop_loop hrad hr0 hrδ.2) hr
  rw [Complex.logChange_eq hfc fun s => ?_] at hlog
  · set E : ℤ := Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β)
    set ε : ℂ := Complex.log (G (T 1) / G 0) - Complex.log (G (T 0) / G 0) with hε
    have hεlt : ‖ε‖ < 2 * π / S.N := by
      refine (norm_sub_le _ _).trans_lt ?_
      rw [two_mul, add_div]
      exact add_lt_add (hball _ (hTmem 1)).2.2.2 (hball _ (hTmem 0)).2.2.2
    have hN : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.N_pos.ne'
    have hdiff : ((S.N * E - K : ℤ) : ℂ) * (2 * π * Complex.I) = S.N * ε := by
      simp only [hfdef, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero] at hlog
      push_cast at hlog ⊢
      field_simp at hlog
      linear_combination -hlog - (S.N : ℂ) * hε
    have habs : |((S.N * E - K : ℤ) : ℝ)| < 1 := by
      have h1 := congrArg (‖·‖) hdiff
      simp only [norm_mul, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_two,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h1
      have h2 : (S.N : ℝ) * ‖ε‖ < 2 * π := by
        rw [lt_div_iff₀ (Nat.cast_pos.2 S.N_pos)] at hεlt
        linarith
      by_contra hle
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hle) Real.two_pi_pos.le]
    have hzero : (S.N : ℤ) * E - K = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast habs
    rw [sub_eq_zero.1 hzero, Nat.cast_sum]
    exact Finset.sum_finset_product' s₂ Finset.univ (fun i => Finset.univ.erase i)
      (fun p => by simp [s₂, eq_comm]) (f := fun i j => ((k (i, j) : ℕ) : ℤ))
  · have hTne : Complex.exp ((Real.log r : ℂ) + (2 * π * s : ℝ) / S.N * Complex.I) = T s := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0, hT]
      rfl
    rw [hfdef, Complex.exp_add, Complex.exp_nat_mul, hTne, Complex.exp_add,
      Complex.exp_log hG0, Complex.exp_log (Complex.slitPlane_ne_zero (hball _ (hTmem s)).2.2.1),
      mul_div_cancel₀ _ hG0, hGdef, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => ((hball _ (hTmem s)).1 p hp).symm

end RootSystem

end SkeinStructure.PlaneCurve
