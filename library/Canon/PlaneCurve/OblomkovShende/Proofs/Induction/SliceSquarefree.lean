/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceGerm
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A germ times a staircase is squarefree

A series regular in `y` whose roots form a root system is radical: a series whose square it
divides vanishes along its roots.  So is its product with a series that vanishes on none of these
roots.  The branches `y ^ N = x` of a staircase are deeper than the degree of what precedes them,
which therefore does not vanish on them near the origin.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.IsRootsOf.isRadical_mul`
* `SkeinStructure.PlaneCurve.squarefree_toSeries_mul_staircase`
-/

open Filter
open scoped Topology
open SkeinStructure.PlaneGerm

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

variable {m n : ℕ}

/-- A series with a root system is radical, and so is its product with a radical series that
vanishes on none of the roots. -/
theorem RootSystem.IsRootsOf.isRadical_mul {S : RootSystem m} {q F : convergentSeries}
    (hS : S.IsRootsOf q) (hF : IsRadical F) (hne : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along F i T ≠ 0) :
    IsRadical (F * q) := by
  refine (isRadical_iff_pow_one_lt 2 one_lt_two).2 fun g hg => ?_
  obtain ⟨a, ha⟩ := hF 2 g ((dvd_mul_right F q).trans hg)
  rcases eq_or_ne F 0 with rfl | hF0
  · simpa using ha
  subst ha
  have h₁ : q ∣ a * a * F := (mul_dvd_mul_iff_left hF0).1 (by
    rwa [show F * (a * a * F) = (F * a) ^ 2 by ring])
  obtain ⟨c, hc⟩ := hS.dvd_of_dvd_mul hne h₁
  refine mul_dvd_mul_left F (hS.dvd fun i => ?_)
  filter_upwards [nhdsWithin_le_nhds (hS.eq_zero i), nhdsWithin_le_nhds
    ((S.tendsto_point hS.isCentred i).eventually
      ((eventually_germFun_mul a a).and (eventually_germFun_mul q c)))] with T h h'
  simp only [RootSystem.along] at h ⊢
  have e := h'.1
  rw [hc, h'.2, Pi.mul_apply, Pi.mul_apply, h, zero_mul] at e
  exact mul_self_eq_zero.1 e.symm

/-- The roots `y = ζ T` of `y ^ N = x` over `x = T ^ N`. -/
def branchSystem (N : ℕ) (hN : 0 < N) : RootSystem N where
  N := N
  N_pos := hN
  root i T := Complex.exp (2 * Real.pi * Complex.I / N) ^ (i : ℕ) * T
  perm := finRotate N
  analyticAt _ := analyticAt_const.mul analyticAt_id
  shift i := Eventually.of_forall fun T => by
    have hz := Complex.isPrimitiveRoot_exp N hN.ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [← mul_assoc, div_mul_eq_mul_div, ← pow_succ, ← pow_eq_pow_mod _ hz.pow_eq_one]
  distinct i j hij := by
    filter_upwards [self_mem_nhdsWithin] with T hT h
    exact hij (Fin.ext ((Complex.isPrimitiveRoot_exp N hN.ne').pow_inj i.2 j.2
      (mul_right_cancel₀ hT h)))

/-- The roots of a branch are `N`-th roots of `T ^ N`. -/
theorem branchSystem_root_pow {N : ℕ} (hN : 0 < N) (i : Fin N) (T : ℂ) :
    (branchSystem N hN).root i T ^ N = T ^ N := by
  simp [branchSystem, mul_pow, pow_right_comm _ (i : ℕ) N,
    (Complex.isPrimitiveRoot_exp N hN.ne').pow_eq_one]

/-- The function of the branch `y ^ N = x` near the origin. -/
theorem eventually_germFun_branch (N : ℕ) :
    germFun (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0) =ᶠ[𝓝 0]
      fun p => p.2 ^ N - p.1 := by
  filter_upwards [eventually_germFun_add
      (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0) (_root_.PlaneCurve.X 0),
    eventually_germFun_X_pow 1 N] with p h h'
  rw [sub_add_cancel, h', Pi.add_apply, germFun_X] at h
  simpa [eq_sub_iff_add_eq] using h.symm

/-- The branch system is the root system of `y ^ N - x`. -/
theorem isRootsOf_branchSystem {N : ℕ} (hN : 1 < N) :
    (branchSystem N (by omega)).IsRootsOf
      (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0) := by
  classical
  have hN0 : 0 < N := by omega
  have hc : (branchSystem N hN0).IsCentred := fun i => by simp [branchSystem]
  refine ⟨⟨fun j hj => ?_, ?_⟩, hc, fun i => ?_⟩
  · simp [_root_.PlaneCurve.X, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X,
      Finsupp.single_eq_single_iff, hj.ne, hN0.ne']
  · simp [_root_.PlaneCurve.X, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X,
      Finsupp.single_eq_single_iff]
  · filter_upwards [((branchSystem N hN0).tendsto_point hc i).eventually
      (eventually_germFun_branch N)] with T hT
    rw [RootSystem.along, hT]
    show (branchSystem N hN0).root i T ^ N - T ^ N = 0
    rw [branchSystem_root_pow hN0, sub_self]

/-- A polynomial with residue `y ^ n` does not vanish near the origin on a branch of depth above
`n`. -/
theorem eventually_toSeries_branch_ne_zero {Q : Polynomial xSeries} (hQ : Q.natDegree = n)
    (hm : Q.Monic) (h0 : (Q.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ n)
    {M : ℕ} (hM : n < M) :
    ∀ᶠ y : ℂ in 𝓝[≠] 0, germFun (toSeries Q) (y ^ M, y) ≠ 0 := by
  have hdvd : ∀ j < n, ∃ c : xSeries, Q.coeff j = xVar * c := fun j hj => by
    rcases eq_or_ne (Q.coeff j) 0 with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨k, u, hk⟩ := exists_pow_mul_unit h
      rcases k with _ | k
      · have h' := congrArg (fun p : Polynomial ℂ => p.coeff j) h0
        have hu : IsUnit (PowerSeries.constantCoeff (xExpansion (Q.coeff j))) := by
          rw [hk, pow_zero, one_mul]
          exact (u.isUnit.map xExpansion).map PowerSeries.constantCoeff
        simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg hj.ne] at h'
        exact absurd h' hu.ne_zero
      · exact ⟨xVar ^ k * u, by rw [hk, pow_succ', mul_assoc]⟩
  choose c hc using hdvd
  let h : ℂ → ℂ := fun y => ∑ j : Fin n, xEval (c j j.2) (y ^ M) * y ^ (j : ℕ)
  have hM0 : (0 : ℂ) ^ M = 0 := zero_pow (by omega)
  have hcont : Continuous fun y : ℂ => y ^ M := continuous_pow M
  have hh : ContinuousAt h 0 := tendsto_finsetSum _ fun j _ =>
    ((analyticAt_germFun_comp (c j j.2).1 (analyticAt_id.pow M) analyticAt_const hM0 rfl
      ).continuousAt.mul (continuousAt_id.pow _))
  have hg : ContinuousAt (fun y => 1 + y ^ (M - n) * h y) 0 :=
    continuousAt_const.add ((continuousAt_id.pow _).mul hh)
  have hne : ∀ᶠ y in 𝓝 (0 : ℂ), 1 + y ^ (M - n) * h y ≠ 0 :=
    hg.eventually_ne (by simp [zero_pow (show M - n ≠ 0 by omega)])
  have hx : Tendsto (fun y : ℂ => ((y ^ M, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
    (hcont.prodMk continuous_const).tendsto' _ _ (by simp [hM0])
  have hp : Tendsto (fun y : ℂ => ((y ^ M, y) : ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
    (hcont.prodMk continuous_id).tendsto' _ _ (by simp [hM0])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne,
    nhdsWithin_le_nhds (hp.eventually (eventually_germFun_toSeries Q)),
    nhdsWithin_le_nhds (eventually_all.2 fun j : Fin n =>
      hx.eventually (eventually_germFun_mul (_root_.PlaneCurve.X 0) (c j j.2).1))]
    with y hy h1 hQy hmul
  rw [hQy]
  have hxe : ∀ j : Fin n, xEval (Q.coeff j) (y ^ M) = y ^ M * xEval (c j j.2) (y ^ M) := fun j => by
    rw [xEval, hc j j.2]
    exact (hmul j).trans (by rw [Pi.mul_apply, germFun_X]; simp [xEval])
  have he : (slice Q (y ^ M)).eval y = y ^ n * (1 + y ^ (M - n) * h y) := by
    rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by
      have := natDegree_slice_le Q (y ^ M)
      omega), Finset.sum_range_succ, coeff_slice, ← hQ, hm.coeff_natDegree, xEval_one, hQ,
      ← Fin.sum_univ_eq_sum_range (fun j => (slice Q (y ^ M)).coeff j * y ^ j)]
    simp only [coeff_slice, hxe]
    have hpow : y ^ M = y ^ n * y ^ (M - n) := by rw [← pow_add, Nat.add_sub_cancel' hM.le]
    rw [mul_add, mul_one, one_mul, add_comm, ← mul_assoc, ← hpow, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hy) h1

/-- A radical series which vanishes on no branch of depth above `n` stays one when a staircase
beside degree `n` is added. -/
theorem isRadical_mul_staircase {Ns : List ℕ} : ∀ {n : ℕ} {F : convergentSeries},
    IsStaircase n Ns → IsRadical F →
    (∀ M, n < M → ∀ᶠ y : ℂ in 𝓝[≠] 0, germFun F (y ^ M, y) ≠ 0) →
    IsRadical (F * (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod) := by
  induction Ns with
  | nil =>
    intro n F _ hF _
    simpa using hF
  | cons N t ih =>
    intro n F hN hF hne
    obtain ⟨h2, h1, ht⟩ := hN
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    have hN0 : 0 < N := by omega
    have hrot : ∀ i, ∀ᶠ T in 𝓝[≠] (0 : ℂ), (branchSystem N hN0).along F i T ≠ 0 := fun i => by
      set z := Complex.exp (2 * Real.pi * Complex.I / N) ^ (i : ℕ)
      have hz : z ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have hmap : Tendsto (fun T => z * T) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul z).tendsto' 0 0 (mul_zero z)).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun T hT => mul_ne_zero hz hT⟩
      filter_upwards [hmap.eventually (hne N (by omega))] with T hT
      have e : (branchSystem N hN0).point i T = ((z * T) ^ N, z * T) :=
        Prod.ext (branchSystem_root_pow hN0 i T).symm rfl
      rwa [RootSystem.along, e]
    refine ih ht ((isRootsOf_branchSystem h1).isRadical_mul hF hrot) fun M hM => ?_
    have hp : Tendsto (fun y : ℂ => ((y ^ M, y) : ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
      ((continuous_pow M).prodMk continuous_id).tendsto' _ _
        (by simp [zero_pow (show M ≠ 0 by omega)])
    have hlt : ∀ᶠ y : ℂ in 𝓝 0, y ^ (M - N) ≠ 1 :=
      (continuous_pow (M - N)).continuousAt.eventually_ne
        (by simp [zero_pow (show M - N ≠ 0 by omega)])
    filter_upwards [self_mem_nhdsWithin, hne M (by omega), nhdsWithin_le_nhds hlt,
      nhdsWithin_le_nhds (hp.eventually ((eventually_germFun_mul F
        (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0)).and (eventually_germFun_branch N)))]
      with y hy hFy hy1 hmul
    rw [hmul.1, Pi.mul_apply, hmul.2]
    refine mul_ne_zero hFy (sub_ne_zero.2 fun e => hy1 ?_)
    rw [show M = (M - N) + N by omega, pow_add] at e
    exact (mul_eq_right₀ (pow_ne_zero _ hy)).1 e.symm

/-- **A germ times a staircase is squarefree**, when the roots of its slices form a root system
and its residue is `y ^ n`. -/
theorem squarefree_toSeries_mul_staircase {n : ℕ} {S : RootSystem n} {Q : Polynomial xSeries}
    (hS : S.IsSliceRoots Q)
    (h0 : (Q.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ n) {Ns : List ℕ}
    (hN : IsStaircase n Ns) :
    Squarefree (toSeries Q *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod) := by
  classical
  obtain ⟨hm, hdeg, hroot⟩ := hS
  have hc : S.IsCentred := fun i =>
    (RootSystem.IsSliceRoots.parametrizes ⟨hm, hdeg, hroot⟩ i.pos h0).1 i
  have hq : S.IsRootsOf (toSeries Q) := by
    have hcoef : ∀ j, MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) j) (toSeries Q).1 =
        if j = n then 1 else 0 := fun j => by
      rw [coeff_toSeries, ← Polynomial.coeff_X_pow, ← h0, Polynomial.coeff_map,
        Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [xExpansion]
    refine ⟨⟨fun j hj => by rw [hcoef, if_neg hj.ne], by simp [hcoef]⟩, hc, fun i => ?_⟩
    filter_upwards [hroot i, (S.tendsto_point hc i).eventually (eventually_germFun_toSeries Q)]
      with T h1 h2
    rwa [RootSystem.along, h2]
  have hrad : IsRadical (toSeries Q) := by
    simpa using hq.isRadical_mul (F := 1) (fun _ _ _ => one_dvd _) fun i => by
      filter_upwards with T
      simp [RootSystem.along, show germFun 1 = fun _ => 1 from funext fun p => by
        simpa using germFun_algebraMap 1 p]
  refine (isRadical_mul_staircase hN hrad fun M hM =>
    eventually_toSeries_branch_ne_zero hdeg hm h0 hM).squarefree ?_
  refine mul_ne_zero hq.isYRegular.ne_zero (List.prod_ne_zero fun h => ?_)
  obtain ⟨N, hmem, h⟩ := List.mem_map.1 h
  have hone : ∀ {n : ℕ} {l : List ℕ}, IsStaircase n l → ∀ N ∈ l, 1 < N := by
    intro n l
    induction l generalizing n with
    | nil => simp
    | cons a t ih => exact fun h N hN => (List.mem_cons.1 hN).elim (fun e => e ▸ h.2.1) (ih h.2.2 N)
  exact (isRootsOf_branchSystem (hone hN N hmem)).isYRegular.ne_zero h

end SkeinStructure.PlaneCurve
