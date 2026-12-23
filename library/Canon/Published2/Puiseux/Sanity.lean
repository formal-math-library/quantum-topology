/-
Tests for Puiseux roots.
-/
import Canon.PlaneCurve.Germ.Sanity
import Canon.Published2.PlaneGerm.Regular.Sanity
import Canon.Published2.Puiseux
import Mathlib.Analysis.Analytic.Constructions

/-!
# Tests for Puiseux roots

The cusp `y² = x³` has the roots `y = ± t³` over `x = t²`, which are exchanged by the monodromy, and
the node `y² = x²` has the roots `y = ± t` over `x = t`, which are not. They parametrise the two
curves and are the roots of the two series. The double line `y² = 0` has no system of two roots. The
monodromy is determined by the roots.
-/

namespace Published2.PuiseuxSanity

open Filter PlaneCurve Puiseux Topology

private theorem neg_one_pow_ne {i j : Fin 2} (h : i ≠ j) : (-1 : ℂ) ^ (i : ℕ) ≠ (-1) ^ (j : ℕ) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num

/-- The roots `± t³` of the cusp over `x = t²`. -/
noncomputable def cusp : RootSystem 2 where
  denominator := 2
  denominator_pos := two_pos
  root i t := (-1) ^ (i : ℕ) * t ^ 3
  analyticAt_root i := by fun_prop
  eventually_ne {i j} h := by
    filter_upwards [self_mem_nhdsWithin] with t ht e
    exact neg_one_pow_ne h (mul_right_cancel₀ (pow_ne_zero 3 ht) e)
  monodromy := Equiv.swap 0 1
  root_monodromy i := .of_forall fun t => by
    rw [show (2 * Real.pi / (2 : ℕ) * Complex.I : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
    fin_cases i <;> simp <;> ring

/-- The roots `± t` of the node over `x = t`. -/
noncomputable def node : RootSystem 2 where
  denominator := 1
  denominator_pos := one_pos
  root i t := (-1) ^ (i : ℕ) * t
  analyticAt_root i := by fun_prop
  eventually_ne {i j} h := by
    filter_upwards [self_mem_nhdsWithin] with t ht e
    exact neg_one_pow_ne h (mul_right_cancel₀ ht e)
  monodromy := 1
  root_monodromy i := .of_forall fun t => by
    rw [Nat.cast_one, div_one, Complex.exp_two_pi_mul_I, one_mul, Equiv.Perm.one_apply]

/-- The two roots `± t³` over `x = t²` are exchanged by the monodromy. -/
theorem exists_rootSystem_cusp : ∃ S : RootSystem 2, S.denominator = 2 ∧
    (∀ i t, S.root i t = (-1) ^ (i : ℕ) * t ^ 3) ∧ S.monodromy = Equiv.swap 0 1 :=
  ⟨cusp, rfl, fun _ _ => rfl, rfl⟩

/-- The monodromy is determined by the roots. -/
theorem monodromy_eq {m : ℕ} {S S' : RootSystem m} (hN : S.denominator = S'.denominator)
    (h : S.root = S'.root) : S.monodromy = S'.monodromy := by
  refine Equiv.ext fun i => by_contra fun hne => ?_
  obtain ⟨t, h1, h2, h3⟩ := ((S.eventually_ne hne).and
    (((S.root_monodromy i).filter_mono nhdsWithin_le_nhds).and
      ((S'.root_monodromy i).filter_mono nhdsWithin_le_nhds))).exists
  rw [hN, h] at h2
  rw [h] at h1
  exact h1 (h2.symm.trans h3)

/-- The point of a root at `t = 0` lies on the line `x = 0`. -/
theorem point_zero_fst {m : ℕ} (S : RootSystem m) (i : Fin m) : (S.point i 0).1 = 0 :=
  zero_pow S.denominator_pos.ne'

/-- The cusp is parametrised by its roots. -/
theorem parametrizes_cusp {S : RootSystem 2} (hN : S.denominator = 2)
    (hS : ∀ i t, S.root i t = (-1) ^ (i : ℕ) * t ^ 3) :
    S.Parametrizes fun p => p.2 ^ 2 - p.1 ^ 3 := by
  refine .of_forall fun p => ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, y⟩ := p
    rw [sub_eq_zero] at h
    rcases eq_or_ne x 0 with rfl | hx
    · obtain rfl : y = 0 := by simpa using h
      exact ⟨0, 0, by simp [RootSystem.point, hN, hS]⟩
    · refine ⟨0, y / x, Prod.ext ?_ ?_⟩
      · rw [RootSystem.point, hN]
        field_simp
        exact h
      · rw [RootSystem.point, hS]
        field_simp
        simp only [Fin.val_zero, pow_zero, one_mul]
        linear_combination y * h
  · rintro ⟨i, t, rfl⟩
    rw [RootSystem.point, hN, hS]
    dsimp only
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, neg_one_sq, one_pow]
    ring

private theorem eval_sub_pow (k : ℕ) (a b : ℂ) :
    eval (X 1 ^ 2 - X 0 ^ k) a b = b ^ 2 - a ^ k := by
  classical
  have hc (d : Fin 2 →₀ ℕ) : MvPowerSeries.coeff d (X 1 ^ 2 - X 0 ^ k : convergentSeries).1 =
      (if d = Finsupp.single 1 2 then 1 else 0) - if d = Finsupp.single 0 k then 1 else 0 := by
    show MvPowerSeries.coeff d
      ((MvPowerSeries.X (R := ℂ) (1 : Fin 2)) ^ 2 - MvPowerSeries.X 0 ^ k) = _
    rw [map_sub, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
      MvPowerSeries.coeff_monomial]
  have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 k := fun h => by
    simpa using DFunLike.congr_fun h 1
  rw [eval, tsum_eq_sum (s := {Finsupp.single 1 2, Finsupp.single 0 k}) fun d hd => ?_,
    Finset.sum_pair hne, hc, hc]
  · simp [hne, hne.symm, sub_eq_add_neg]
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rw [hc, if_neg hd.1, if_neg hd.2]
    simp

/-- The roots of the cusp are the roots of the series `y² - x³`. -/
theorem isRootsOf_cusp : cusp.IsRootsOf (X 1 ^ 2 - X 0 ^ 3) where
  isYRegular := PlaneGerm.RegularSanity.isYRegular_cusp
  root_zero i := by simp [cusp]
  eval_eq_zero i := .of_forall fun t => by
    rw [eval_sub_pow]
    show ((-1) ^ (i : ℕ) * t ^ 3) ^ 2 - (t ^ 2) ^ 3 = 0
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, neg_one_sq, one_pow]
    ring

/-- The roots of the node are the roots of the series `y² - x²`. -/
theorem isRootsOf_node : node.IsRootsOf (X 1 ^ 2 - X 0 ^ 2) where
  isYRegular := PlaneGerm.RegularSanity.isYRegular_sub_pow two_ne_zero
  root_zero i := by simp [node]
  eval_eq_zero i := .of_forall fun t => by
    rw [eval_sub_pow]
    show ((-1) ^ (i : ℕ) * t) ^ 2 - (t ^ 1) ^ 2 = 0
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, neg_one_sq, one_pow]
    ring

/-- The roots of the cusp are not the roots of the node. -/
theorem not_isRootsOf_cusp : ¬ cusp.IsRootsOf (X 1 ^ 2 - X 0 ^ 2) := fun h => by
  obtain ⟨t, h0, h1, h2⟩ := (((h.eval_eq_zero 0).filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)))).exists
  rw [eval_sub_pow] at h0
  replace h0 : ((-1) ^ 0 * t ^ 3) ^ 2 - (t ^ 2) ^ 2 = 0 := h0
  have h3 : t ^ 4 * (t ^ 2 - 1) = 0 := by linear_combination h0
  have h4 : t ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero 4 h1))
  have h5 : ‖t‖ ^ 2 = 1 := by rw [← norm_pow, h4, norm_one]
  rw [dist_zero_right] at h2
  nlinarith [norm_nonneg t]

/-- A series that vanishes on the line `x = 0` has no system of roots. -/
theorem not_isRootsOf_X_mul {m : ℕ} (S : RootSystem m) (f : convergentSeries) :
    ¬ S.IsRootsOf (X 0 * f) := fun h => by
  obtain ⟨i, j, -, hi, -⟩ := PlaneGerm.RegularSanity.isYRegular_mul_iff.1 h.isYRegular
  exact PlaneGerm.RegularSanity.not_isYRegular_X hi

/-- The double line `y² = 0` has no system of two roots. -/
theorem not_isRootsOf_double (S : RootSystem 2) : ¬ S.IsRootsOf (X 1 ^ 2) := fun h => by
  have h0 (i : Fin 2) : ∀ᶠ t in 𝓝[≠] 0, S.root i t = 0 := by
    filter_upwards [(h.eval_eq_zero i).filter_mono nhdsWithin_le_nhds] with t ht
    rw [← one_mul (X 1 ^ 2), ← pow_zero (X 0), PlaneCurve.Sanity.eval_X_pow_mul, pow_zero, one_mul] at ht
    exact (pow_eq_zero_iff two_ne_zero).1 ht
  obtain ⟨t, h1, h2, h3⟩ :=
    ((h0 0).and ((h0 1).and (S.eventually_ne (show (0 : Fin 2) ≠ 1 by decide)))).exists
  exact h3 (h1.trans h2.symm)

end Published2.PuiseuxSanity
