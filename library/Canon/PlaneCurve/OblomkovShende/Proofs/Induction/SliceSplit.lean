/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceGerm
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Append
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Operations
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Twist

/-!
# Root systems of slices under blow-up, splitting and translation

Evaluation of a polynomial over the series in `x` at a germ of roots is a ring map, so the roots of
the slices of `x ^ n W₀ (x, y / x)` are `x` times those of `W₀`, the roots of a product with
coprime residual parts are those of the factors, told apart by their starting values, and a
translation of the roots translates the polynomial.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.HasBraid.of_relabel`: labels do not matter.
* `SkeinStructure.PlaneCurve.exists_strictSystem`: the roots after a blow-up.
* `SkeinStructure.PlaneCurve.RootSystem.IsSliceRoots.exists_append`: the roots of two factors.
* `SkeinStructure.PlaneCurve.RootSystem.IsSliceRoots.translate`: translated roots.
-/

open Filter Polynomial Metric
open scoped Topology
open SkeinStructure.PlaneGerm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

variable {n : ℕ}

/-- Equal germs of roots at two labellings make the braid of one system the braid of the other. -/
theorem RootSystem.HasBraid.of_relabel {S S' : RootSystem n} {β : Braid.BraidGroup n}
    (h : S.HasBraid β) (e : Fin n ≃ Fin n) (hN : S'.N = S.N)
    (hr : ∀ i, S'.root (e i) =ᶠ[𝓝 0] S.root i) : S'.HasBraid β := by
  have hperm : ∀ i, S'.perm (e i) = e (S.perm i) := fun i => by
    by_contra hne
    have ht : Tendsto (fun T => Complex.exp (2 * Real.pi / S.N * Complex.I) * T)
        (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_const_mul (Complex.exp (2 * Real.pi / S.N * Complex.I))).tendsto 0
    obtain ⟨T, hT, hd⟩ := ((((S'.shift (e i)).and ((S.shift i).and
      ((ht.eventually (hr i)).and (hr (S.perm i))))).filter_mono nhdsWithin_le_nhds).and
        (S'.distinct _ _ hne)).exists
    obtain ⟨h1, h2, h3, h4⟩ := hT
    rw [hN] at h1
    exact hd (h1.symm.trans (h3.trans (h2.trans h4.symm)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hr)
  filter_upwards [h, Ioo_mem_nhdsGT hδ] with r hβ hrδ
  refine HasPlaneBraid.of_relabel e.symm (σ := S.perm) (Equiv.ext fun i => ?_) ?_
  · simp [hperm i]
  · convert hβ using 1
    funext a θ
    show S'.root (e a) (S'.param r θ) = S.root a (S.param r θ)
    rw [show S'.param r θ = S.param r θ by simp [RootSystem.param, hN]]
    exact hball _ (mem_ball_zero_iff.2 (by rw [S.norm_param, abs_of_pos hrδ.1]; exact hrδ.2)) a

/-- The function `T ↦ a (T ^ N)` of a series in `x`, as a germ. -/
def axisGerm {N : ℕ} (hN : 0 < N) : xSeries →+* Germ (𝓝 (0 : ℂ)) ℂ :=
  have ht : Tendsto (fun T : ℂ => (T ^ N, (0 : ℂ))) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hN.ne', Prod.zero_eq_mk] using
      (((continuous_pow N).prodMk (continuous_const (y := (0 : ℂ)))).tendsto (0 : ℂ))
  { toFun := fun a => ((fun T => xEval a (T ^ N) : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ)
    map_one' := Germ.coe_eq.2 (Eventually.of_forall fun T => xEval_one _)
    map_mul' := fun a b => Germ.coe_eq.2
      ((ht.eventually (eventually_germFun_mul a.1 b.1)).mono fun T hT => hT)
    map_zero' := Germ.coe_eq.2 (Eventually.of_forall fun T => xEval_zero _)
    map_add' := fun a b => Germ.coe_eq.2
      ((ht.eventually (eventually_germFun_add a.1 b.1)).mono fun T hT => hT) }

variable {N : ℕ} (hN : 0 < N)

/-- A constant series is a constant germ. -/
theorem axisGerm_algebraMap (c : ℂ) :
    axisGerm hN (algebraMap ℂ xSeries c) = ((fun _ => c : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) :=
  Germ.coe_eq.2 (Eventually.of_forall fun _ => germFun_algebraMap c _)

/-- The variable is `T ^ N`. -/
theorem axisGerm_xVar :
    axisGerm hN xVar = ((fun T => T ^ N : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) := by
  refine Germ.coe_eq.2 ?_
  have ht : Tendsto (fun T : ℂ => (T ^ N, (0 : ℂ))) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hN.ne', Prod.zero_eq_mk] using
      (((continuous_pow N).prodMk (continuous_const (y := (0 : ℂ)))).tendsto (0 : ℂ))
  exact (ht.eventually (eventually_germFun_X_pow 0 1)).mono fun T hT => by
    simpa [xEval, xVar] using hT

/-- The slices of a polynomial at a function of `T`, as evaluation in the ring of germs. -/
theorem eval₂_axisGerm (P : Polynomial xSeries) (g : ℂ → ℂ) :
    P.eval₂ (axisGerm hN) (g : Germ (𝓝 (0 : ℂ)) ℂ) =
      ((fun T => (slice P (T ^ N)).eval (g T) : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) := by
  rw [eval₂_eq_sum_range, show (fun T => (slice P (T ^ N)).eval (g T)) =
    ∑ j ∈ Finset.range (P.natDegree + 1), fun T => xEval (P.coeff j) (T ^ N) * g T ^ j from
      funext fun T => by simp [slice, eval_finsetSum, Finset.sum_apply]]
  exact (Finset.sum_congr rfl fun j _ => rfl).trans
    (map_sum (Germ.coeRingHom (𝓝 (0 : ℂ)))
      (fun j T => xEval (P.coeff j) (T ^ N) * g T ^ j) _).symm

include hN in
/-- The value of a series in `x` along a power of `T` is analytic. -/
theorem analyticAt_slice_eval (P : Polynomial xSeries) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun T => (slice P (T ^ N)).eval (g T)) 0 := by
  simp only [slice, eval_finsetSum, eval_monomial]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_germFun_comp _ (analyticAt_id.pow N) analyticAt_const (zero_pow hN.ne') rfl).fun_mul
      (hg.fun_pow j)

namespace RootSystem.IsSliceRoots

variable {S : RootSystem n} {P : Polynomial xSeries}

/-- The roots are roots in the ring of germs. -/
theorem eval₂_eq_zero (hS : S.IsSliceRoots P) (i : Fin n) :
    P.eval₂ (axisGerm S.N_pos) (S.root i : Germ (𝓝 (0 : ℂ)) ℂ) = 0 := by
  rw [eval₂_axisGerm]
  exact Germ.coe_eq.2 (hS.2.2 i)

/-- Translated roots are the roots of the translated polynomial. -/
protected theorem translate (hS : S.IsSliceRoots P) (c : ℂ) :
    (S.translate (fun _ => c) analyticAt_const
      (Filter.Eventually.of_forall fun _ => rfl)).IsSliceRoots
      (P.comp (Polynomial.X - Polynomial.C (algebraMap ℂ xSeries c) : Polynomial xSeries)) := by
  refine ⟨hS.1.comp_X_sub_C _, by rw [natDegree_comp, natDegree_X_sub_C, mul_one, hS.2.1],
    fun i => Germ.coe_eq.1 ?_⟩
  show ((fun T => (slice (P.comp _) (T ^ S.N)).eval (S.root i T + c) : ℂ → ℂ) :
    Germ (𝓝 (0 : ℂ)) ℂ) = _
  rw [← eval₂_axisGerm S.N_pos, eval₂_comp, eval₂_sub, eval₂_X, eval₂_C, axisGerm_algebraMap,
    ← Germ.coe_sub,
    show ((fun T => S.root i T + c) - fun _ => c : ℂ → ℂ) = S.root i from
      funext fun T => add_sub_cancel_right _ c, hS.eval₂_eq_zero i]
  rfl

end RootSystem.IsSliceRoots

/-- The roots of the slices of `x ^ n W₀ (x, y / x)` are `T ^ N` times roots of the slices of
`W₀`. -/
theorem exists_strictSystem {W₀ : Polynomial xSeries} (S : RootSystem n)
    (hS : S.IsSliceRoots (W₀.scaleRoots xVar)) (hW : W₀.Monic) :
    ∃ S₀ : RootSystem n, S₀.N = S.N ∧ S₀.IsSliceRoots W₀ ∧
      ∀ i, S.root i =ᶠ[𝓝 0] S₀.twist.root i := by
  have hdeg : W₀.natDegree = n := by rw [← natDegree_scaleRoots W₀ xVar]; exact hS.2.1
  -- the quotients are roots, so bounded
  have hquot : ∀ i, ∀ᶠ T in 𝓝[≠] (0 : ℂ),
      (slice W₀ (T ^ S.N)).eval (S.root i T / T ^ S.N) = 0 := fun i => by
    have h : ∀ᶠ T in 𝓝 (0 : ℂ),
        (slice (W₀.scaleRoots xVar) (T ^ S.N)).eval (S.root i T) = 0 := hS.2.2 i
    have hfac : ∀ᶠ T in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (n + 1),
        xEval ((W₀.scaleRoots xVar).coeff j) (T ^ S.N) =
          xEval (W₀.coeff j) (T ^ S.N) * (T ^ S.N) ^ (n - j) :=
      (Finset.range (n + 1)).eventually_all.2 fun j _ => Germ.coe_eq.1 <| by
        show axisGerm S.N_pos _ = _
        rw [coeff_scaleRoots, hdeg, map_mul, map_pow, axisGerm_xVar]
        rfl
    filter_upwards [nhdsWithin_le_nhds h, nhdsWithin_le_nhds hfac, self_mem_nhdsWithin]
      with T h1 h2 h3
    have hT : (T ^ S.N : ℂ) ≠ 0 := pow_ne_zero _ h3
    simp only [slice, eval_finsetSum, eval_monomial, hdeg, natDegree_scaleRoots] at h1 ⊢
    refine Or.resolve_left (mul_eq_zero.1 (?_ : (T ^ S.N) ^ n * _ = 0)) (pow_ne_zero _ hT)
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [h2 j hj, div_pow, show (T ^ S.N) ^ n = (T ^ S.N) ^ j * (T ^ S.N) ^ (n - j) by
      rw [← pow_add, Nat.add_sub_cancel' hjn]]
    field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, ∀ᶠ T in 𝓝[≠] (0 : ℂ), ‖S.root i T / T ^ S.N‖ ≤ M := by
    refine ⟨1 + ∑ j ∈ Finset.range n, (‖xEval (W₀.coeff j) 0‖ + 1), fun i => ?_⟩
    have hb : ∀ᶠ T in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range n,
        ‖xEval (W₀.coeff j) (T ^ S.N)‖ ≤ ‖xEval (W₀.coeff j) 0‖ + 1 :=
      (Finset.range n).eventually_all.2 fun j _ => by
        have hc : ContinuousAt (fun T : ℂ => xEval (W₀.coeff j) (T ^ S.N)) 0 :=
          (analyticAt_germFun_comp _ (analyticAt_id.pow S.N) analyticAt_const
            (zero_pow S.N_pos.ne') rfl).continuousAt
        exact hc.norm.eventually_le_const (by simp [zero_pow S.N_pos.ne'])
    filter_upwards [hquot i, nhdsWithin_le_nhds hb] with T h1 h2
    set z := S.root i T / T ^ S.N
    by_contra hz
    push Not at hz
    simp only [slice, eval_finsetSum, eval_monomial, eval_add, hdeg, Finset.sum_range_succ] at h1
    rw [show W₀.coeff n = 1 by rw [← hdeg]; exact hW.coeff_natDegree, xEval_one, one_mul] at h1
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => by positivity)) hz
    have hle : ‖z‖ ^ n ≤ (∑ j ∈ Finset.range n, (‖xEval (W₀.coeff j) 0‖ + 1)) * ‖z‖ ^ (n - 1) := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_right h1, norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul (h2 j hj) (pow_le_pow_right₀ hz1.le
        (Nat.le_sub_one_of_lt (Finset.mem_range.1 hj))) (by positivity) (by positivity)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hle
      linarith
    · rw [show ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]] at hle
      linarith [le_of_mul_le_mul_right hle (pow_pos (one_pos.trans hz1) _)]
  -- so analytic
  have hord : ∀ i, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ T in 𝓝 0, S.root i T = T ^ S.N * g T := by
    intro i
    have hk : (S.N : ℕ∞) ≤ analyticOrderAt (S.root i) 0 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
      obtain ⟨g, hg, hg0, hev⟩ := (S.analyticAt i).analyticOrderAt_eq_natCast.1 hk.symm
      rw [← hk, Nat.cast_lt] at hlt
      have hlim : Tendsto (fun T : ℂ => ‖T‖ ^ (S.N - k) * (M + 1)) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
          (((continuous_norm (E := ℂ)).pow (S.N - k)).tendsto 0).mul_const (M + 1)
      obtain ⟨T, ⟨hT1, hT2, hT3⟩, hTne, hT0⟩ :=
        (((hev.and ((hlim.eventually_lt_const (half_pos (norm_pos_iff.2 hg0))).and
          (hg.continuousAt.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hg0))))
            ).filter_mono nhdsWithin_le_nhds).and ((hM i).and self_mem_nhdsWithin)).exists
      simp only [sub_zero, smul_eq_mul] at hT1
      have hle : ‖g T‖ ≤ ‖T‖ ^ (S.N - k) * M := by
        rw [hT1, norm_div, norm_mul, norm_pow, norm_pow,
          div_le_iff₀ (pow_pos (norm_pos_iff.2 hT0) _)] at hTne
        refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 hT0) k)
        rwa [mul_comm (‖T‖ ^ (S.N - k)), mul_left_comm, ← pow_add, Nat.add_sub_cancel' hlt.le]
      nlinarith [pow_nonneg (norm_nonneg T) (S.N - k)]
    obtain ⟨g, hg, hev⟩ := (natCast_le_analyticOrderAt (S.analyticAt i)).1 hk
    exact ⟨g, hg, hev.mono fun T h => by simpa using h⟩
  choose g hg hev using hord
  have hshift : ∀ i, ∀ᶠ T in 𝓝 0,
      g i (Complex.exp (2 * Real.pi / S.N * Complex.I) * T) = g (S.perm i) T := by
    intro i
    set ω := Complex.exp (2 * Real.pi / S.N * Complex.I) with hω
    have hωN : ω ^ S.N = 1 := by
      rw [hω, ← Complex.exp_nat_mul, ← mul_assoc,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 S.N_pos.ne'), Complex.exp_two_pi_mul_I]
    have ht : Tendsto (fun T => ω * T) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul ω).tendsto 0
    refine ((hg i).fun_comp_of_eq (analyticAt_const.fun_mul analyticAt_id) (by simp)
      ).frequently_eq_iff_eventually_eq (hg (S.perm i)) |>.1 (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (hev i)), nhdsWithin_le_nhds (S.shift i),
      nhdsWithin_le_nhds (hev (S.perm i)), self_mem_nhdsWithin] with T h1 h2 h3 h4
    rw [h2, h3, mul_pow, hωN, one_mul] at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ h4) h1).symm
  refine ⟨⟨S.N, S.N_pos, g, S.perm, hg, hshift, fun i j hij => ?_⟩, rfl,
    ⟨hW, hdeg, fun i => ?_⟩, fun i => hev i⟩
  · filter_upwards [nhdsWithin_le_nhds (hev i), nhdsWithin_le_nhds (hev j), S.distinct i j hij]
      with T h1 h2 h3 h4
    exact h3 (by rw [h1, h2, h4])
  · refine ((analyticAt_slice_eval S.N_pos W₀ (hg i)).frequently_eq_iff_eventually_eq
      analyticAt_const).1 (Eventually.frequently ?_)
    filter_upwards [hquot i, nhdsWithin_le_nhds (hev i), self_mem_nhdsWithin] with T h1 h2 h3
    rwa [h2, mul_div_cancel_left₀ _ (pow_ne_zero _ h3)] at h1

/-- The roots of a product of factors with coprime residual parts are those of the factors, told
apart by their starting values. -/
theorem RootSystem.IsSliceRoots.exists_append {S : RootSystem n} {P Q : Polynomial xSeries}
    (hS : S.IsSliceRoots (P * Q)) (hP : P.Monic) (hQ : Q.Monic)
    (hc : IsCoprime (P.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion))
      (Q.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion))) :
    ∃ (hn : P.natDegree + Q.natDegree = n) (S₁ : RootSystem P.natDegree)
      (S₂ : RootSystem Q.natDegree) (hN : S₁.N = S₂.N)
      (hne : ∀ i j, S₁.root i 0 ≠ S₂.root j 0) (e : Fin n ≃ Fin n),
      S₁.IsSliceRoots P ∧ S₂.IsSliceRoots Q ∧ S₁.N = S.N ∧
      ∀ i, S.root (e i) =ᶠ[𝓝 0] (S₁.append S₂ hN hne).root (Fin.cast hn.symm i) := by
  classical
  have hn : P.natDegree + Q.natDegree = n := by rw [← hP.natDegree_mul hQ]; exact hS.2.1
  let φ : Polynomial xSeries → Fin n → ℂ → ℂ := fun R i T => (slice R (T ^ S.N)).eval (S.root i T)
  have hmul : ∀ i, ∀ᶠ T in 𝓝 (0 : ℂ), φ P i T * φ Q i T = 0 := fun i => Germ.coe_eq.1 <| by
    show ((φ P i * φ Q i : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) = _
    rw [Germ.coe_mul, ← eval₂_axisGerm S.N_pos, ← eval₂_axisGerm S.N_pos, ← eval₂_mul,
      hS.eval₂_eq_zero i]
    rfl
  have hzero : ∀ R i, φ R i 0 = (R.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion)).eval
      (S.root i 0) := fun R i => by
    show (slice R (0 ^ S.N)).eval _ = _
    rw [zero_pow S.N_pos.ne', slice_zero, Polynomial.map_map]
  let A : Fin n → Prop := fun i => φ P i 0 = 0
  have hAP : ∀ i, A i → (∀ᶠ T in 𝓝 (0 : ℂ), φ P i T = 0) ∧ φ Q i 0 ≠ 0 := fun i hi => by
    have hQ0 : φ Q i 0 ≠ 0 := fun hq => by
      obtain ⟨u, w, h⟩ := hc
      have := congrArg (eval (S.root i 0)) h
      rw [eval_add, eval_mul, eval_mul, ← hzero, ← hzero, hq, hi] at this
      simp at this
    refine ⟨?_, hQ0⟩
    filter_upwards [hmul i, ((analyticAt_slice_eval S.N_pos Q
      (S.analyticAt i)).continuousAt.eventually_ne hQ0)] with T h1 h2
    exact (mul_eq_zero.1 h1).resolve_right h2
  have hAQ : ∀ i, ¬ A i → ∀ᶠ T in 𝓝 (0 : ℂ), φ Q i T = 0 := fun i hi => by
    filter_upwards [hmul i, ((analyticAt_slice_eval S.N_pos P
      (S.analyticAt i)).continuousAt.eventually_ne hi)] with T h1 h2
    exact (mul_eq_zero.1 h1).resolve_left h2
  have hcount : ∀ (R : Polynomial xSeries), R.Monic → ∀ p : Fin n → Prop,
      (∀ i, p i → ∀ᶠ T in 𝓝 (0 : ℂ), φ R i T = 0) → Fintype.card {i // p i} ≤ R.natDegree := by
    intro R hR p hp
    obtain ⟨T, h1, h2⟩ := (((eventually_all.2 fun i : {i // p i} => hp i i.2).filter_mono
      nhdsWithin_le_nhds).and eventually_injective).exists
    by_contra hlt
    push Not at hlt
    refine (monic_slice hR (T ^ S.N)).1.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : {i // p i} => S.root i T) (fun i j hij => Subtype.ext (h2 hij)) h1 ?_)
    rw [(monic_slice hR _).2]
    exact hlt
  have hcA : Fintype.card {i // A i} = P.natDegree := by
    have h1 := hcount P hP A fun i hi => (hAP i hi).1
    have h2 := hcount Q hQ (fun i => ¬ A i) hAQ
    rw [Fintype.card_subtype_compl, Fintype.card_fin] at h2
    have h3 : Fintype.card {i // A i} ≤ n :=
      (Fintype.card_subtype_le A).trans_eq (Fintype.card_fin n)
    omega
  have hcB : Fintype.card {i // ¬ A i} = Q.natDegree := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcA]
    omega
  have hinv : ∀ i, A (S.perm i) ↔ A i := fun i => by
    have h : S.root i 0 = S.root (S.perm i) 0 := by simpa using (S.shift i).self_of_nhds
    simp only [A, hzero, h]
  let eA : Fin P.natDegree ≃ {i // A i} := (Fintype.equivFinOfCardEq hcA).symm
  let eB : Fin Q.natDegree ≃ {i // ¬ A i} := (Fintype.equivFinOfCardEq hcB).symm
  let part {d : ℕ} {p : Fin n → Prop} (e : Fin d ≃ {i // p i}) (hp : ∀ i, p (S.perm i) ↔ p i) :
      RootSystem d :=
    { N := S.N
      N_pos := S.N_pos
      root := fun j => S.root (e j)
      perm := (e.trans (S.perm.subtypePerm hp)).trans e.symm
      analyticAt := fun j => S.analyticAt _
      shift := fun j => by
        filter_upwards [S.shift (e j)] with T hT
        simp [hT]
      distinct := fun i j hij => S.distinct _ _ fun h => hij (e.injective (Subtype.ext h)) }
  let F : Fin (P.natDegree + Q.natDegree) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((eA.sumCongr eB).trans (Equiv.sumCompl A))
  refine ⟨hn, part eA hinv, part eB (fun i => not_congr (hinv i)), rfl, fun i j h => ?_,
    (finCongr hn.symm).trans F, ⟨hP, rfl, fun j => (hAP _ (eA j).2).1⟩,
    ⟨hQ, rfl, fun j => hAQ _ (eB j).2⟩, rfl, fun i => ?_⟩
  · exact (eB j).2 (show φ P _ 0 = 0 by
      rw [hzero, show S.root (eB j) 0 = S.root (eA i) 0 from h.symm, ← hzero]
      exact (eA i).2)
  · show S.root (F (Fin.cast hn.symm i)) =ᶠ[𝓝 0]
      Fin.append (part eA hinv).root (part eB _).root (Fin.cast hn.symm i)
    generalize Fin.cast hn.symm i = k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · rw [Fin.append_left]
      simp [F, part]
    · rw [Fin.append_right]
      simp [F, part]

end SkeinStructure.PlaneCurve

end
