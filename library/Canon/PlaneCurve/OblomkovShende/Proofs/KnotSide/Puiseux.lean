/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem
import Canon.PlaneCurve.OblomkovShende.Proofs.SingularityLink
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Periodic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Puiseux roots of a plane curve germ

The branches over a half plane of logarithms `ζ` come back after `N` turns, `N` the order of the
monodromy, so their slopes are analytic functions of `T = exp (ζ / N)`, also at `T = 0`.  They
give a root system over `x = T ^ N`.  A root system of a germ has as many roots as the order of
the germ on the axis `x = 0`: on a small circle the germ divided by the product over the roots
tends to its restriction divided by a power, and the maximum principle carries the bounds inside.

## Main results

* `SkeinStructure.PlaneCurve.RootDisc.Branches.exists_rootSystem`: the root system of branches.
* `SkeinStructure.PlaneCurve.RootSystem.eq_of_parametrizes`: the number of roots.
* `SkeinStructure.PlaneCurve.exists_rootSystem_parametrizes`: a reduced germ has a root system.
-/

open scoped Topology
open Filter Metric Asymptotics

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Complex

namespace RootDisc.Branches

variable {G : ℂ × ℂ → ℂ} {D : RootDisc G} (B : D.Branches)

open scoped Classical in
/-- The slope of a branch as a function of `z = -i ζ`, zero off the half plane. -/
private def slopeFun (i : Fin B.m) (z : ℂ) : ℂ :=
  if I * z ∈ D.halfPlane then B.v i (I * z) else 0

/-- The monodromy has positive order. -/
private theorem monodromy_order_pos : 0 < orderOf B.monodromy :=
  (isOfFinOrder_of_finite B.monodromy).orderOf_pos

/-- The length of a full cycle of the monodromy. -/
private def cuspPeriod : ℝ := 2 * Real.pi * orderOf B.monodromy

/-- The period of the cusp is positive. -/
private theorem cuspPeriod_pos : 0 < B.cuspPeriod :=
  mul_pos Real.two_pi_pos (Nat.cast_pos.2 B.monodromy_order_pos)

/-- The slope of a branch is periodic. -/
private theorem periodic_slopeFun (i : Fin B.m) :
    Function.Periodic (B.slopeFun i) (B.cuspPeriod : ℂ) := fun z => by
  have e : I * (z + B.cuspPeriod) =
      I * z + ((orderOf B.monodromy : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [cuspPeriod]; push_cast; ring
  by_cases hz : I * z ∈ D.halfPlane
  · have hz' : I * (z + B.cuspPeriod) ∈ D.halfPlane :=
      e ▸ add_int_period_mem_halfPlane hz _
    simp only [slopeFun, if_pos hz, if_pos hz']
    rw [e, B.shift_zpow _ i _ hz, zpow_natCast, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  · have hz' : ¬ I * (z + B.cuspPeriod) ∈ D.halfPlane := fun h => hz (by
      have h' := add_int_period_mem_halfPlane h (-(orderOf B.monodromy : ℤ))
      rw [e] at h'
      convert h' using 1
      push_cast; ring)
    simp only [slopeFun, if_neg hz, if_neg hz']

/-- The slope of a branch is holomorphic on the rotated half plane. -/
private theorem differentiableAt_slopeFun (i : Fin B.m) {z : ℂ} (hz : I * z ∈ D.halfPlane) :
    DifferentiableAt ℂ (B.slopeFun i) z := by
  have ho : IsOpen {u : ℂ | I * u ∈ D.halfPlane} :=
    D.isOpen_halfPlane.preimage (continuous_const.mul continuous_id)
  exact (((B.differentiableOn i).differentiableAt (D.isOpen_halfPlane.mem_nhds hz)).comp z
    (differentiableAt_id.const_mul I)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (ho.mem_nhds hz) fun u hu => if_pos hu)

/-- The slope of a branch as a function of `T`. -/
private def slopeRoot (i : Fin B.m) : ℂ → ℂ :=
  Function.Periodic.cuspFunction B.cuspPeriod (B.slopeFun i)

/-- The parameter of the cusp in the logarithm. -/
private theorem qParam_eq (ζ : ℂ) :
    Function.Periodic.qParam B.cuspPeriod (-I * ζ) = exp (ζ / orderOf B.monodromy) := by
  have hN : (orderOf B.monodromy : ℂ) ≠ 0 := Nat.cast_ne_zero.2 B.monodromy_order_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Function.Periodic.qParam, cuspPeriod]
  congr 1
  push_cast
  field_simp
  linear_combination (-ζ) * I_sq

/-- The root series gives the slope of the branch. -/
private theorem slopeRoot_exp (i : Fin B.m) {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) :
    B.slopeRoot i (exp (ζ / orderOf B.monodromy)) = B.v i ζ := by
  have e : I * (-I * ζ) = ζ := by linear_combination (-ζ) * I_sq
  rw [← qParam_eq, slopeRoot,
    Function.Periodic.eq_cuspFunction B.cuspPeriod_pos.ne' (B.periodic_slopeFun i), slopeFun, e,
    if_pos hζ]

/-- The root series is holomorphic off the origin. -/
private theorem differentiableAt_slopeRoot_exp (i : Fin B.m) {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) :
    DifferentiableAt ℂ (B.slopeRoot i) (exp (ζ / orderOf B.monodromy)) := by
  rw [← qParam_eq]
  refine Function.Periodic.differentiableAt_cuspFunction B.cuspPeriod_pos.ne'
    (B.periodic_slopeFun i) (B.differentiableAt_slopeFun i ?_)
  rwa [show I * (-I * ζ) = ζ by linear_combination (-ζ) * I_sq]

/-- The root series is holomorphic at the origin. -/
private theorem differentiableAt_slopeRoot_zero (i : Fin B.m) :
    DifferentiableAt ℂ (B.slopeRoot i) 0 := by
  refine Function.Periodic.differentiableAt_cuspFunction_zero B.cuspPeriod_pos
    (B.periodic_slopeFun i) ?_ ?_
  · refine eventually_of_mem (preimage_mem_comap (Ioi_mem_atTop (-Real.log D.δ))) fun z hz => ?_
    refine B.differentiableAt_slopeFun i ?_
    show (I * z).re < Real.log D.δ
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    linarith [show -Real.log D.δ < z.im from hz]
  · refine IsBigO.of_bound D.C (Eventually.of_forall fun z => ?_)
    rw [Pi.one_apply, norm_one, mul_one, slopeFun]
    split
    · next h => exact (B.norm_lt i _ h).le
    · rw [norm_zero]; linarith [D.one_le]

/-- Every nonzero `T` of the disc is `exp (ζ / N)` for some `ζ` of the half plane over `T ^ N`. -/
private theorem exists_log {T : ℂ} (hT : T ≠ 0)
    (h : ‖T‖ < Real.exp (Real.log D.δ / orderOf B.monodromy)) :
    ∃ ζ ∈ D.halfPlane, exp (ζ / orderOf B.monodromy) = T ∧
      exp ζ = T ^ orderOf B.monodromy := by
  have hN : (orderOf B.monodromy : ℂ) ≠ 0 := Nat.cast_ne_zero.2 B.monodromy_order_pos.ne'
  refine ⟨orderOf B.monodromy * log T, ?_, ?_, ?_⟩
  · show ((orderOf B.monodromy : ℂ) * log T).re < Real.log D.δ
    rw [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, log_re]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hT)).2 h
    rw [lt_div_iff₀ (Nat.cast_pos.2 B.monodromy_order_pos)] at this
    linarith
  · rw [mul_div_cancel_left₀ _ hN, exp_log hT]
  · rw [exp_nat_mul, exp_log hT]

/-- **The root system of branches over a half plane.** -/
theorem exists_rootSystem (h0 : G 0 = 0) :
    ∃ S : RootSystem B.m, S.IsCentred ∧ S.Parametrizes G ∧
      ∀ i, S.root i =O[𝓝 0] fun T => T ^ S.N := by
  set N := orderOf B.monodromy with hNdef
  have hN : 0 < N := B.monodromy_order_pos
  set R := Real.exp (Real.log D.δ / N) with hRdef
  have hR : 0 < R := Real.exp_pos _
  set root : Fin B.m → ℂ → ℂ := fun i T => T ^ N * B.slopeRoot i T with hroot
  set ω := exp (2 * Real.pi / N * I) with hω
  have hωN : ω ^ N = 1 := by
    rw [hω, ← exp_nat_mul, show (N : ℂ) * (2 * Real.pi / N * I) = 2 * Real.pi * I by
      field_simp [Nat.cast_ne_zero.2 hN.ne'], exp_two_pi_mul_I]
  have han : ∀ i, AnalyticOnNhd ℂ (root i) (ball 0 R) := fun i => by
    refine DifferentiableOn.analyticOnNhd (fun T hT => ?_) isOpen_ball
    refine ((differentiableAt_id.pow N).mul ?_).differentiableWithinAt
    rcases eq_or_ne T 0 with rfl | hT0
    · exact B.differentiableAt_slopeRoot_zero i
    · obtain ⟨ζ, hζ, e, -⟩ := B.exists_log hT0 (mem_ball_zero_iff.1 hT)
      exact e ▸ B.differentiableAt_slopeRoot_exp i hζ
  have hshift : ∀ i, ∀ T ∈ ball (0 : ℂ) R, root i (ω * T) = root (B.monodromy i) T := by
    intro i T hT
    simp only [hroot, mul_pow, hωN, one_mul]
    rcases eq_or_ne T 0 with rfl | hT0
    · simp [zero_pow hN.ne']
    · obtain ⟨ζ, hζ, e, -⟩ := B.exists_log hT0 (mem_ball_zero_iff.1 hT)
      have hζ' : ζ + 2 * Real.pi * I ∈ D.halfPlane := D.add_period_mem_halfPlane hζ
      have e' : ω * T = exp ((ζ + 2 * Real.pi * I) / N) := by
        rw [← e, hω, ← exp_add]
        congr 1
        ring
      rw [e', B.slopeRoot_exp i hζ', B.shift i ζ hζ, ← B.slopeRoot_exp _ hζ, e]
  have hinj : ∀ T ∈ ball (0 : ℂ) R, T ≠ 0 → ∀ i j, root i T = root j T → i = j := by
    intro T hT hT0 i j hij
    obtain ⟨ζ, hζ, e, -⟩ := B.exists_log hT0 (mem_ball_zero_iff.1 hT)
    have := mul_left_cancel₀ (pow_ne_zero N hT0) hij
    rw [← e, B.slopeRoot_exp i hζ, B.slopeRoot_exp j hζ] at this
    exact B.injective i j ζ hζ this
  refine ⟨⟨N, hN, root, B.monodromy, fun i => han i 0 (mem_ball_self hR),
    fun i => eventually_of_mem (ball_mem_nhds 0 hR) (hshift i), fun i j hij => ?_⟩,
    fun i => by simp [hroot, zero_pow hN.ne'],
    ⟨R, ⟨hR, han, hshift, hinj⟩, ?_⟩, fun i => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hR), self_mem_nhdsWithin] with T hT hT0 e
    exact hij (hinj T hT hT0 i j e)
  · have hC : 0 < D.C := lt_of_lt_of_le one_pos D.one_le
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (lt_min D.δ_pos (mul_pos hC D.δ_pos))] with p hp
    rw [mem_ball_zero_iff, lt_min_iff] at hp
    refine ⟨fun hG => ?_, fun ⟨i, T, hT, e⟩ => ?_⟩
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact ⟨⟨0, B.m_pos⟩, 0, mem_ball_self hR, by simp [hroot, zero_pow hN.ne', Prod.zero_eq_mk]⟩
      have hcone := D.cone p hp0 hp.2 hG
      have hx : p.1 ≠ 0 := fun h => by
        rw [h, norm_zero, mul_zero] at hcone
        exact (norm_nonneg _).not_gt hcone
      have hζ : log p.1 ∈ D.halfPlane := by
        show (log p.1).re < _
        rw [log_re]
        exact Real.log_lt_log (norm_pos_iff.2 hx) ((norm_fst_le p).trans_lt hp.1)
      have hpt : point (log p.1, p.2 / p.1) = p := by
        simp [point, exp_log hx, div_mul_cancel₀ _ hx]
      obtain ⟨i, hi⟩ := B.exhaust _ hζ (p.2 / p.1)
        (by rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hx)]; exact hcone.le)
        (by rw [RootDisc.slopeEq, hpt, hG])
      have hpow : exp (log p.1 / N) ^ N = p.1 := by
        rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne'), exp_log hx]
      refine ⟨i, exp (log p.1 / N), mem_ball_zero_iff.2 ?_, Prod.ext hpow.symm ?_⟩
      · rw [norm_exp, hRdef, Real.exp_lt_exp, div_natCast_re]
        exact div_lt_div_of_pos_right hζ (Nat.cast_pos.2 hN)
      · simp only [hroot]
        rw [hpow, B.slopeRoot_exp i hζ, hi, mul_div_cancel₀ _ hx]
    · rcases eq_or_ne T 0 with rfl | hT0
      · rw [e]
        simpa [hroot, zero_pow hN.ne', Prod.zero_eq_mk] using h0
      · obtain ⟨ζ, hζ, e1, e2⟩ := B.exists_log hT0 (mem_ball_zero_iff.1 hT)
        have h := B.slopeEq_eq_zero i ζ hζ
        rw [RootDisc.slopeEq, point] at h
        rw [e]
        simp only [hroot]
        rw [← e1, B.slopeRoot_exp i hζ, e1, ← e2, mul_comm]
        exact h
  · simpa [hroot] using (isBigO_refl (fun T : ℂ => T ^ N) (𝓝 0)).mul
      ((B.differentiableAt_slopeRoot_zero i).continuousAt.isBigO_one ℂ)

end RootDisc.Branches

namespace RootSystem

variable {n : ℕ} (S : RootSystem n)

/-- The roots over `T` are the same as those over any `T'` with the same power. -/
theorem exists_root_eq {δ : ℝ} (h : S.IsRadius δ) {T T' : ℂ} (hT : T ∈ ball (0 : ℂ) δ)
    (hT0 : T ≠ 0) (e : T' ^ S.N = T ^ S.N) (i : Fin n) : ∃ j, S.root i T' = S.root j T := by
  have : NeZero S.N := ⟨S.N_pos.ne'⟩
  obtain ⟨k, -, hk⟩ := (isPrimitiveRoot_exp S.N S.N_pos.ne').eq_pow_of_pow_eq_one
    (ξ := T' / T) (by rw [div_pow, e, div_self (pow_ne_zero _ hT0)])
  rw [show T' = exp (2 * Real.pi * I / S.N) ^ k * T by rw [hk, div_mul_cancel₀ _ hT0]]
  clear e hk
  have hω : ‖exp (2 * Real.pi * I / S.N)‖ = 1 := by simp [norm_exp]
  induction k generalizing T with
  | zero => exact ⟨i, by simp⟩
  | succ k ih =>
    have hk : exp (2 * Real.pi * I / S.N) * T ∈ ball (0 : ℂ) δ := by
      rwa [mem_ball_zero_iff, norm_mul, hω, one_mul, ← mem_ball_zero_iff]
    obtain ⟨j, hj⟩ := ih hk (mul_ne_zero (exp_ne_zero _) hT0)
    refine ⟨S.perm j, ?_⟩
    rw [pow_succ, mul_assoc, hj, show 2 * (Real.pi : ℂ) * I / S.N = 2 * Real.pi / S.N * I by ring]
    exact h.shift j T hT

end RootSystem

/-- A function with zeros at distinct points is the product of the linear factors and a
differentiable function. -/
theorem exists_eq_prod_mul {W : Set ℂ} (hW : IsOpen W) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h W)
    (s : Finset ℂ) (hs : ∀ r ∈ s, r ∈ W) (hz : ∀ r ∈ s, h r = 0) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u W ∧ ∀ y, h y = (∏ r ∈ s, (y - r)) * u y := by
  induction s using Finset.induction with
  | empty => exact ⟨h, hh, by simp⟩
  | @insert r s hr ih =>
    obtain ⟨u, hu, e⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      (fun x hx => hz x (Finset.mem_insert_of_mem hx))
    have hur : u r = 0 := by
      have := (e r).symm.trans (hz r (Finset.mem_insert_self r s))
      refine (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun x hx => ?_)
      exact sub_ne_zero.2 fun h' => hr (h' ▸ hx)
    refine ⟨dslope u r,
      (differentiableOn_dslope (hW.mem_nhds (hs r (Finset.mem_insert_self r s)))).2 hu,
      fun y => ?_⟩
    have := sub_smul_dslope u r y
    rw [hur, sub_zero, smul_eq_mul] at this
    rw [e, ← this, Finset.prod_insert hr]
    ring

/-- Bounds on the circle of a function with simple zeros at the roots of a product, relative to
that product, hold in the disc. -/
private theorem bounds_in_disc {n : ℕ} {h : ℂ → ℂ} {r : Fin n → ℂ} (hr : Function.Injective r)
    {ρ R A B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hh : DifferentiableOn ℂ h (ball 0 R))
    (hrρ : ∀ i, ‖r i‖ < ρ) (hz : ∀ i, h (r i) = 0) (hd : ∀ i, deriv h (r i) ≠ 0)
    (hall : ∀ y ∈ closedBall (0 : ℂ) ρ, h y = 0 → ∃ i, r i = y) (hB : 0 < B)
    (hcirc : ∀ y ∈ sphere (0 : ℂ) ρ,
      ‖h y‖ ≤ A * ‖∏ i, (y - r i)‖ ∧ B * ‖∏ i, (y - r i)‖ ≤ ‖h y‖)
    {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) ρ) :
    ‖h y‖ ≤ A * ‖∏ i, (y - r i)‖ ∧ B * ‖∏ i, (y - r i)‖ ≤ ‖h y‖ := by
  classical
  have hmem : ∀ i, r i ∈ ball (0 : ℂ) R := fun i => mem_ball_zero_iff.2 ((hrρ i).trans hρR)
  obtain ⟨u, hu, e⟩ := exists_eq_prod_mul isOpen_ball hh (Finset.univ.image r)
    (by simpa using hmem) (by simpa using hz)
  have e' : ∀ z, h z = (∏ i, (z - r i)) * u z := fun z => by
    rw [e, Finset.prod_image hr.injOn]
  have hne : ∀ z ∈ closedBall (0 : ℂ) ρ, u z ≠ 0 := by
    intro z hz' hu0
    obtain ⟨i, rfl⟩ := hall z hz' (by rw [e', hu0, mul_zero])
    refine hd i ?_
    have hP : HasDerivAt (fun z => ∏ j, (z - r j))
        (deriv (fun z => ∏ j, (z - r j)) (r i)) (r i) :=
      (by fun_prop : DifferentiableAt ℂ (fun z => ∏ j, (z - r j)) (r i)).hasDerivAt
    have := hP.mul ((hu.differentiableAt (isOpen_ball.mem_nhds (hmem i))).hasDerivAt)
    rw [hu0, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i)), mul_zero, zero_mul,
      add_zero] at this
    exact (this.congr_of_eventuallyEq (Eventually.of_forall e')).deriv
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hcl : DiffContOnCl ℂ u (ball 0 ρ) :=
    DifferentiableOn.diffContOnCl (by rw [closure_ball _ hρ.ne']; exact hu.mono hsub)
  have hcl' : DiffContOnCl ℂ (fun z => (u z)⁻¹) (ball 0 ρ) := DifferentiableOn.diffContOnCl
    (by rw [closure_ball _ hρ.ne']; exact (hu.mono hsub).inv hne)
  have hpos : ∀ z ∈ sphere (0 : ℂ) ρ, 0 < ‖∏ i, (z - r i)‖ := fun z hz' =>
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h' =>
      (hrρ i).ne (by rw [← h']; exact mem_sphere_zero_iff_norm.1 hz'))
  have hy' : y ∈ closure (ball (0 : ℂ) ρ) := by rwa [closure_ball _ hρ.ne']
  have hsph : ∀ z ∈ frontier (ball (0 : ℂ) ρ), z ∈ sphere (0 : ℂ) ρ := fun z hz' => by
    rwa [frontier_ball _ hρ.ne'] at hz'
  have hup : ‖u y‖ ≤ A := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl
    (fun z hz' => le_of_mul_le_mul_left (by
      have := (hcirc z (hsph z hz')).1
      rw [e', norm_mul] at this
      linarith) (hpos z (hsph z hz'))) hy'
  have hlow : ‖(u y)⁻¹‖ ≤ B⁻¹ := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl'
    (fun z hz' => by
      rw [norm_inv]
      refine inv_anti₀ hB (le_of_mul_le_mul_left ?_ (hpos z (hsph z hz')))
      have := (hcirc z (hsph z hz')).2
      rw [e', norm_mul] at this
      linarith) hy'
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hne y hy)) hB] at hlow
  rw [e', norm_mul, mul_comm A, mul_comm B]
  exact ⟨mul_le_mul_of_nonneg_left hup (norm_nonneg _),
    mul_le_mul_of_nonneg_left hlow (norm_nonneg _)⟩

/-- **The number of roots** is the order of the function on the axis `x = 0`. -/
theorem RootSystem.eq_of_parametrizes {m n : ℕ} (S : RootSystem m) (hc : S.IsCentred)
    {G : ℂ × ℂ → ℂ} (hp : S.Parametrizes G)
    (hdiff : ∀ᶠ p in 𝓝 0, DifferentiableAt ℂ G p)
    (hreg : ∀ᶠ p in 𝓝[≠] 0, G p = 0 → fderiv ℂ G p (0, 1) ≠ 0)
    {c : ℂ} (hc0 : c ≠ 0) {K : ℝ}
    (hG : ∀ᶠ y in 𝓝 0, ‖G (0, y) - c * y ^ n‖ ≤ K * ‖y‖ ^ (n + 1)) : m = n := by
  obtain ⟨δ, hS, hev⟩ := hp
  obtain ⟨R, hR, hball⟩ := eventually_nhds_iff_ball.1
    (hev.and (hdiff.and (eventually_nhdsWithin_iff.1 hreg)))
  obtain ⟨R', hR', hball'⟩ := eventually_nhds_iff_ball.1 hG
  set a := ‖c‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hc0
  set ρ := min (R / 2) (min (R' / 2) (a / (2 * (|K| + 1)))) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hρR : ρ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have haxis : ∀ y : ℂ, ‖y‖ ≤ ρ →
      a / 2 * ‖y‖ ^ n ≤ ‖G (0, y)‖ ∧ ‖G (0, y)‖ ≤ 2 * a * ‖y‖ ^ n := by
    intro y hy
    have hK : |K| * ‖y‖ ≤ a / 2 := by
      have h1 : ρ ≤ a / (2 * (|K| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg K, norm_nonneg y]
    have hb := hball' y (mem_ball_zero_iff.2 ((hy.trans ((min_le_right _ _).trans
      (min_le_left _ _))).trans_lt (by linarith)))
    have hsmall : ‖G (0, y) - c * y ^ n‖ ≤ a / 2 * ‖y‖ ^ n := hb.trans (by
      rw [pow_succ]
      calc K * (‖y‖ ^ n * ‖y‖) ≤ |K| * (‖y‖ ^ n * ‖y‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ = |K| * ‖y‖ * ‖y‖ ^ n := by ring
        _ ≤ a / 2 * ‖y‖ ^ n := mul_le_mul_of_nonneg_right hK (by positivity))
    have e : ‖c * y ^ n‖ = a * ‖y‖ ^ n := by rw [norm_mul, norm_pow]
    constructor
    · have := norm_sub_norm_le (c * y ^ n) (G (0, y))
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_norm_add_norm_sub' (G (0, y)) (c * y ^ n)
      have : 0 ≤ a * ‖y‖ ^ n := by positivity
      linarith
  have hroot : ∀ i, Tendsto (S.root i) (𝓝 0) (𝓝 0) := fun i => by
    simpa only [hc i] using (S.analyticAt i).continuousAt.tendsto
  have hpow : Tendsto (fun T : ℂ => T ^ S.N) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow S.N_pos.ne'] using (continuous_pow S.N).tendsto (0 : ℂ)
  set t : ℝ := 1 / 128 with ht
  -- near `T = 0` the function and the product of the factors are near their limits on the axis
  have hclose : ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ ρ → ∀ᶠ q : ℂ × ℂ in 𝓝 (0, y),
      a / 4 * ‖q.2‖ ^ n ≤ ‖G (q.1 ^ S.N, q.2)‖ ∧ ‖G (q.1 ^ S.N, q.2)‖ ≤ 4 * a * ‖q.2‖ ^ n ∧
      ‖q.2‖ ^ m / 2 ≤ ‖∏ i, (q.2 - S.root i q.1)‖ ∧
      ‖∏ i, (q.2 - S.root i q.1)‖ ≤ 2 * ‖q.2‖ ^ m := by
    intro y hy0 hy
    have hy' : ((0, y) : ℂ × ℂ) ∈ ball 0 R :=
      mem_ball_zero_iff.2 (by simpa [Prod.norm_def] using hy.trans_lt hρR)
    have hcG : ContinuousAt (fun q : ℂ × ℂ => G (q.1 ^ S.N, q.2)) (0, y) :=
      ContinuousAt.comp (g := G) (f := fun q : ℂ × ℂ => (q.1 ^ S.N, q.2))
        (by simpa [zero_pow S.N_pos.ne'] using (hball _ hy').2.1.continuousAt) (by fun_prop)
    have hc2 : Tendsto (fun q : ℂ × ℂ => ‖q.2‖) (𝓝 (0, y)) (𝓝 ‖y‖) :=
      (continuous_norm.comp continuous_snd).tendsto _
    have hcP : Tendsto (fun q : ℂ × ℂ => ‖∏ i, (q.2 - S.root i q.1)‖) (𝓝 (0, y))
        (𝓝 (‖y‖ ^ m)) := by
      have h := (tendsto_finsetProd Finset.univ fun i _ =>
        (continuous_snd.tendsto ((0 : ℂ), y)).sub
          ((hroot i).comp (continuous_fst.tendsto ((0 : ℂ), y)))).norm
      simpa using h
    have hyn : 0 < ‖y‖ ^ n := by positivity
    have hym : 0 < ‖y‖ ^ m := by positivity
    obtain ⟨h1, h2⟩ := haxis y hy
    have hG' := hcG.norm
    rw [ContinuousAt, zero_pow S.N_pos.ne'] at hG'
    refine ((((hc2.pow n).const_mul (a / 4)).eventually_lt hG' (by nlinarith)).and
      ((hG'.eventually_lt ((hc2.pow n).const_mul (4 * a)) (by nlinarith)).and
      ((((hc2.pow m).div_const 2).eventually_lt hcP (by linarith)).and
      (hcP.eventually_lt ((hc2.pow m).const_mul 2) (by linarith))))).mono fun q hq => ?_
    exact ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  have hcirc : ∀ᶠ T in 𝓝 (0 : ℂ), ∀ y ∈ sphere (0 : ℂ) ρ,
      a / 4 * ρ ^ n ≤ ‖G (T ^ S.N, y)‖ ∧ ‖G (T ^ S.N, y)‖ ≤ 4 * a * ρ ^ n ∧
      ρ ^ m / 2 ≤ ‖∏ i, (y - S.root i T)‖ ∧ ‖∏ i, (y - S.root i T)‖ ≤ 2 * ρ ^ m := by
    refine ((isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually
      (P := fun T y => a / 4 * ‖y‖ ^ n ≤ ‖G (T ^ S.N, y)‖ ∧
        ‖G (T ^ S.N, y)‖ ≤ 4 * a * ‖y‖ ^ n ∧ ‖y‖ ^ m / 2 ≤ ‖∏ i, (y - S.root i T)‖ ∧
        ‖∏ i, (y - S.root i T)‖ ≤ 2 * ‖y‖ ^ m) fun y hy =>
      hclose y (ne_zero_of_mem_sphere hρ.ne' ⟨y, hy⟩) (mem_sphere_zero_iff_norm.1 hy).le).mono
      fun T hT y hy => ?_
    simpa only [mem_sphere_zero_iff_norm.1 hy] using hT y hy
  have htρ : ‖((t * ρ : ℝ) : ℂ)‖ = t * ρ := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt : ∀ᶠ T in 𝓝 (0 : ℂ),
      a / 4 * (t * ρ) ^ n ≤ ‖G (T ^ S.N, ((t * ρ : ℝ) : ℂ))‖ ∧
      ‖G (T ^ S.N, ((t * ρ : ℝ) : ℂ))‖ ≤ 4 * a * (t * ρ) ^ n ∧
      (t * ρ) ^ m / 2 ≤ ‖∏ i, (((t * ρ : ℝ) : ℂ) - S.root i T)‖ ∧
      ‖∏ i, (((t * ρ : ℝ) : ℂ) - S.root i T)‖ ≤ 2 * (t * ρ) ^ m := by
    have h := hclose ((t * ρ : ℝ) : ℂ) (ofReal_ne_zero.2 (by positivity))
      (by rw [htρ, ht]; linarith)
    have := (((continuous_id (X := ℂ)).prodMk continuous_const).tendsto' (0 : ℂ)
      ((0 : ℂ), ((t * ρ : ℝ) : ℂ)) rfl).eventually h
    refine this.mono fun T hT => ?_
    simp only [id, htρ] at hT
    exact hT
  have hall : ∀ᶠ T in 𝓝[≠] (0 : ℂ), T ∈ ball (0 : ℂ) δ ∧ ‖T ^ S.N‖ < R ∧
      ∀ i, ‖S.root i T‖ < ρ := by
    have h1 : ∀ᶠ T in 𝓝 (0 : ℂ), T ∈ ball (0 : ℂ) δ := ball_mem_nhds 0 hS.pos
    have h2 : ∀ᶠ T in 𝓝 (0 : ℂ), ‖T ^ S.N‖ < R :=
      (tendsto_zero_iff_norm_tendsto_zero.1 hpow).eventually_lt_const hR
    have h3 : ∀ᶠ T in 𝓝 (0 : ℂ), ∀ i, ‖S.root i T‖ < ρ := eventually_all.2 fun i =>
      (tendsto_zero_iff_norm_tendsto_zero.1 (hroot i)).eventually_lt_const hρ
    exact (h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds
  have hne0 : ∀ᶠ T in 𝓝[≠] (0 : ℂ), T ≠ 0 := self_mem_nhdsWithin
  obtain ⟨T, ⟨hTδ, hTR, hTρ⟩, hT0, hcT, hpT⟩ :=
    (hall.and (hne0.and ((hcirc.and hpt).filter_mono nhdsWithin_le_nhds))).exists
  have hmem : ∀ y : ℂ, ‖y‖ < R → (T ^ S.N, y) ∈ ball (0 : ℂ × ℂ) R := fun y hy => by
    rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt hTR hy
  have hne : ∀ y : ℂ, (T ^ S.N, y) ≠ (0 : ℂ × ℂ) := fun y h =>
    pow_ne_zero S.N hT0 (congrArg Prod.fst h)
  have hzero : ∀ i, G (T ^ S.N, S.root i T) = 0 := fun i =>
    (hball _ (hmem _ ((hTρ i).trans hρR))).1.2 ⟨i, T, hTδ, rfl⟩
  have hpair : ∀ y, HasDerivAt (fun z : ℂ => (T ^ S.N, z)) ((0, 1) : ℂ × ℂ) y := fun y =>
    (hasDerivAt_const y (T ^ S.N)).prodMk (hasDerivAt_id y)
  set A := 8 * a * ρ ^ n / ρ ^ m with hA
  set B := a * ρ ^ n / (8 * ρ ^ m) with hB
  have key := bounds_in_disc (h := fun y => G (T ^ S.N, y)) (r := fun i => S.root i T)
    (A := A) (B := B) (fun i j => hS.injective T hTδ hT0 i j) hρ hρR
    (fun y hy => ((hball _ (hmem y (mem_ball_zero_iff.1 hy))).2.1.hasFDerivAt.comp_hasDerivAt y
      (hpair y)).differentiableAt.differentiableWithinAt)
    hTρ hzero (fun i => by
      have h := hball _ (hmem _ ((hTρ i).trans hρR))
      rw [show (fun y => G (T ^ S.N, y)) = G ∘ fun z => (T ^ S.N, z) from rfl,
        (h.2.1.hasFDerivAt.comp_hasDerivAt _ (hpair _)).deriv]
      exact h.2.2 (hne _) (hzero i))
    (fun y hy h0 => by
      obtain ⟨i, T', hT', e⟩ := (hball _ (hmem y
        ((mem_closedBall_zero_iff.1 hy).trans_lt hρR))).1.1 h0
      obtain ⟨j, hj⟩ := S.exists_root_eq hS hTδ hT0 (congrArg Prod.fst e).symm i
      exact ⟨j, hj.symm.trans (congrArg Prod.snd e).symm⟩)
    (by positivity) (fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := hcT y hy
      constructor
      · calc ‖G (T ^ S.N, y)‖ ≤ A * (ρ ^ m / 2) := h2.trans (le_of_eq (by
              rw [hA]; field_simp; ring))
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      · calc B * ‖∏ i, (y - S.root i T)‖ ≤ B * (2 * ρ ^ m) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = a / 4 * ρ ^ n := by rw [hB]; field_simp; ring
          _ ≤ _ := h1)
    (y := ((t * ρ : ℝ) : ℂ)) (mem_closedBall_zero_iff.2 (by rw [htρ, ht]; linarith))
  obtain ⟨h1, h2, h3, h4⟩ := hpT
  have hup : t ^ n ≤ 64 * t ^ m := by
    have h := h1.trans (key.1.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
    rw [mul_pow, mul_pow, hA] at h
    field_simp at h
    nlinarith [h, mul_pos (mul_pos ha0 (pow_pos hρ n)) (pow_pos hρ m)]
  have hlow : t ^ m ≤ 64 * t ^ n := by
    have h := (mul_le_mul_of_nonneg_left h3 (show 0 ≤ B by positivity)).trans (key.2.trans h2)
    rw [mul_pow, mul_pow, hB] at h
    field_simp at h
    nlinarith [h, mul_pos (mul_pos ha0 (pow_pos hρ n)) (pow_pos hρ m)]
  have key' : ∀ p q : ℕ, t ^ p ≤ 64 * t ^ q → q ≤ p := fun p q h => by
    by_contra hpq
    have : t ^ q ≤ t ^ (p + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num [ht]) (by omega)
    rw [pow_succ, show t ^ p * t = t ^ p / 128 by rw [ht]; ring] at this
    linarith [pow_pos (show 0 < t by positivity) p]
  exact le_antisymm (key' _ _ hup) (key' _ _ hlow)

/-- In unitary coordinates off the tangent cone a reduced germ has a root system with as many
roots as its order, none tangent to the axis. -/
theorem exists_rootSystem_of_form_ne_zero {f : convergentSeries}
    (hf0 : MvPowerSeries.constantCoeff f.1 = 0) (hf : Squarefree f) {n : ℕ} (hn : IsOrder f n)
    {w : ℂ × ℂ} (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (hform : form f n w ≠ 0) :
    ∃ S : RootSystem n, S.IsCentred ∧ S.Parametrizes (germFun f ∘ rotate w) ∧
      ∀ i, S.root i =O[𝓝 0] fun T => T ^ S.N := by
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_radius hf0 hf hn hform
  obtain ⟨D⟩ := exists_rootDisc_germFun hn hf0 hw hform hδ hreg
  obtain ⟨B⟩ := D.exists_branches
  obtain ⟨r, hr, hconv⟩ := exists_convergesOn f
  obtain ⟨K, hK, hbound⟩ := exists_bound_sub_form hconv hn (half_pos hr) (half_lt_self hr)
  have h0 : germFun f 0 = 0 := by
    have h := hbound 0 (by simp; positivity)
    have hform0 : form f n (0 : ℂ × ℂ) = 0 := by
      simpa [zero_pow (hn.pos hf0).ne', Prod.zero_eq_mk] using form_mul f n 0 w.1 w.2
    rw [hform0, norm_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero] at h
    exact norm_le_zero_iff.1 h
  obtain ⟨S, hc, hp, ho⟩ := B.exists_rootSystem (by simpa using h0)
  have hball : ball (0 : ℂ × ℂ) (D.C * D.δ) ∈ 𝓝 0 :=
    ball_mem_nhds _ (mul_pos (lt_of_lt_of_le one_pos D.one_le) D.δ_pos)
  have hm : B.m = n := by
    refine S.eq_of_parametrizes hc hp (eventually_of_mem hball fun p hp' =>
      (D.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hp')) ?_
      hform (K := K) ?_
    · filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with p hp1 hp2 hp3
      exact D.regular p hp2 (mem_ball_zero_iff.1 hp1) hp3
    · filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with y hy
      have hrot : rotate w (0, y) = (y * w.1, y * w.2) := by
        rw [rotate_apply]; ext <;> simp [mul_comm]
      have hnw : ‖((y * w.1, y * w.2) : ℂ × ℂ)‖ ≤ ‖y‖ := by
        rw [Prod.norm_def]
        simp only [norm_mul]
        refine max_le (mul_le_of_le_one_right (norm_nonneg y) ?_)
          (mul_le_of_le_one_right (norm_nonneg y) ?_) <;>
          nlinarith [norm_nonneg w.1, norm_nonneg w.2, sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
      rw [Function.comp_apply, hrot, mul_comm (form f n w), ← form_mul f n y w.1 w.2]
      exact (hbound _ (hnw.trans (mem_ball_zero_iff.1 hy).le)).trans (by gcongr)
  subst hm
  exact ⟨S, hc, hp, ho⟩

/-- **A reduced germ has a root system.** -/
theorem exists_rootSystem_parametrizes {f : convergentSeries}
    (hf0 : MvPowerSeries.constantCoeff f.1 = 0) (hf : Squarefree f) :
    ∃ (n : ℕ) (w : ℂ × ℂ) (S : RootSystem n), IsOrder f n ∧ form f n w ≠ 0 ∧
      ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1 ∧ S.IsCentred ∧ S.Parametrizes (germFun f ∘ rotate w) ∧
      ∀ i, S.root i =O[𝓝 0] fun T => T ^ S.N := by
  obtain ⟨n, hn⟩ := exists_isOrder hf.ne_zero
  obtain ⟨w, hw, hform⟩ := exists_unit_form_ne_zero hn
  obtain ⟨S, h⟩ := exists_rootSystem_of_form_ne_zero hf0 hf hn hw hform
  exact ⟨n, w, S, hn, hform, hw, h⟩

end SkeinStructure.PlaneCurve
