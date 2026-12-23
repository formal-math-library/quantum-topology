/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.MilnorDrop
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSquarefree
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.Split
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.ExponentSum
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Branches
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Growth

/-!
# The Milnor number of a germ times a staircase

A series regular of order `n` in `y` meets a branch `x = y ^ N` with `n < N` in `n` points, and
the colength of `(g, g_y)` is the Milnor number plus the order minus one.  By additivity of the
colength one branch adds `2 n - 1` to the Milnor number, and by induction a staircase beside a
germ gives the Milnor number in terms of the exponent sum of the braid of the germ.

## Main results

* `SkeinStructure.PlaneCurve.milnorNumber_mul_branch`: one branch.
* `SkeinStructure.PlaneCurve.milnorNumber_toSeries_mul_staircase`: a staircase beside a germ.
-/

open Filter Module
open scoped Topology
open SkeinStructure.PlaneGerm
open MvPowerSeries (coeff constantCoeff)

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries milnorNumber partialDeriv)

variable {n N : ℕ} {F : convergentSeries}

/-- Along a branch `x = y ^ N` a series regular of order `n < N` in `y` has order `n`. -/
theorem analyticOrderNatAt_along_branchSystem (hF : IsYRegular n F) (hN : n < N) (i : Fin N) :
    (∀ᶠ T in 𝓝[≠] 0, (branchSystem N (by omega)).along F i T ≠ 0) ∧
      analyticOrderNatAt ((branchSystem N (by omega)).along F i) 0 = n := by
  classical
  set S := branchSystem N (show 0 < N by omega)
  have hc : S.IsCentred := fun j => by simp [S, branchSystem]
  obtain ⟨P, hP, hdeg, hlow, u, hu⟩ := exists_weierstrass hF
  obtain ⟨R, hR⟩ : Polynomial.C xVar ∣ P - Polynomial.X ^ n := by
    refine (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun j => ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases lt_trichotomy j n with hj | rfl | hj
    · have h : P.coeff j ∈ LinearMap.ker (lowCoeffs 1) := funext fun l => by
        rw [lowCoeffs_apply, Subsingleton.elim l 0]
        simpa using hlow j hj
      rw [ker_lowCoeffs, Submodule.restrictScalars_mem, Ideal.mem_span_singleton, pow_one] at h
      rwa [if_neg hj.ne, sub_zero]
    · rw [if_pos rfl, ← hdeg, hP.coeff_natDegree, sub_self]
      exact dvd_zero _
    · rw [if_neg hj.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hj), sub_self]
      exact dvd_zero _
  have hser : F * u = _root_.PlaneCurve.X 1 ^ n + _root_.PlaneCurve.X 0 * toSeries R := by
    rw [hu, sub_eq_iff_eq_add'.1 hR, map_add, map_pow, map_mul]
    simp [toSeries, xVar]
  have hu0 : S.along u i 0 ≠ 0 := by
    rw [RootSystem.along, show S.point i 0 = 0 from Prod.ext (zero_pow S.N_pos.ne') (hc i),
      germFun_apply_zero]
    exact (u.isUnit.map (constantCoeff.comp convergentSeries.val.toRingHom)).ne_zero
  set z := Complex.exp (2 * Real.pi * Complex.I / N) ^ (i : ℕ)
  have hu' := S.analyticAt_along hc (u : convergentSeries) i
  have hR' := S.analyticAt_along hc (toSeries R) i
  set g : ℂ → ℂ := fun T => (z ^ n + T ^ (N - n) * S.along (toSeries R) i T) / S.along u i T
  have hg : AnalyticAt ℂ g 0 :=
    (analyticAt_const.add ((analyticAt_id.pow _).mul hR')).div hu' hu0
  have hg0 : g 0 ≠ 0 := by
    simp [g, zero_pow (show N - n ≠ 0 by omega), hu0, z, Complex.exp_ne_zero]
  have heq : ∀ᶠ T in 𝓝 0, S.along F i T = T ^ n * g T := by
    filter_upwards [hu'.continuousAt.eventually_ne hu0, (S.tendsto_point hc i).eventually
      ((eventually_germFun_mul F u).and ((eventually_germFun_add (_root_.PlaneCurve.X 1 ^ n)
        (_root_.PlaneCurve.X 0 * toSeries R)).and ((eventually_germFun_X_pow 1 n).and
          (eventually_germFun_mul (_root_.PlaneCurve.X 0) (toSeries R)))))]
      with T hne h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [hser, h2, Pi.add_apply, h3, h4, Pi.mul_apply, Pi.mul_apply, germFun_X] at h1
    rw [mul_div_assoc', eq_div_iff hne]
    refine h1.symm.trans ?_
    rw [show (S.point i T).1 = T ^ N from rfl, show (S.point i T).2 = z * T from rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, RootSystem.along]
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN.le]
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0)] with T h1 h2 h3
    rw [h1]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  · rw [analyticOrderNatAt, (S.analyticAt_along hc F i).analyticOrderAt_eq_natCast.2
      ⟨g, hg, hg0, heq.mono fun T h => by simpa using h⟩, ENat.toNat_natCast]

/-- A series regular of order `n < N` in `y` is no zero divisor modulo a branch `x = y ^ N` and
meets it with multiplicity `n`. -/
theorem finrank_quotient_branch (hF : IsYRegular n F) (hN : n < N) (h1 : 1 < N) :
    (∀ t, _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0 ∣ t * F →
        _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0 ∣ t) ∧
      Module.Finite ℂ (convergentSeries ⧸
        Ideal.span {_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0, F}) ∧
      finrank ℂ (convergentSeries ⧸
        Ideal.span {_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0, F}) = n := by
  have hS := isRootsOf_branchSystem h1
  have h := fun i => analyticOrderNatAt_along_branchSystem hF hN i
  obtain ⟨hfin, hrank⟩ := hS.finrank_mul_eq fun i => (h i).1
  refine ⟨fun t => hS.dvd_of_dvd_mul fun i => (h i).1, hfin,
    Nat.eq_of_mul_eq_mul_left (branchSystem N (by omega)).N_pos (hrank.trans ?_)⟩
  rw [Finset.sum_congr rfl fun i _ => (h i).2]
  simp [branchSystem]

/-- For a reduced series regular of order `n` in `y` the colength of `(g, g_y)` is the Milnor
number plus `n - 1`. -/
theorem finrank_quotient_partialDeriv {n : ℕ} {g : convergentSeries}
    (hg : IsYRegular (n + 1) g) (hsq : Squarefree g) :
    (∀ t, partialDeriv 1 g ∣ t * g → partialDeriv 1 g ∣ t) ∧
      Module.Finite ℂ (convergentSeries ⧸ Ideal.span {g, partialDeriv 1 g}) ∧
      finrank ℂ (convergentSeries ⧸ Ideal.span {g, partialDeriv 1 g}) = milnorNumber g + n := by
  obtain ⟨h1, -, h3, -, h5⟩ := finrank_add_of_dvd_partialDeriv
    (hg.constantCoeff_eq_zero n.succ_pos) (eventually_partialDeriv_ne_zero hg hsq) n _
    (isYRegular_partialDeriv hg) dvd_rfl
  exact ⟨h1, h3, h5⟩

/-- Modulo `a` the derivative of `a b` in `y` is `a_y b`. -/
theorem span_pair_partialDeriv_mul (a b : convergentSeries) :
    Ideal.span {partialDeriv 1 (a * b), a} = Ideal.span {a, partialDeriv 1 a * b} := by
  rw [Ideal.span_pair_comm, partialDeriv_mul]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;>
    rintro z (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_span_pair]
  · exact ⟨1, 0, by ring⟩
  · exact ⟨partialDeriv 1 b, 1, by ring⟩
  · exact ⟨1, 0, by ring⟩
  · exact ⟨-partialDeriv 1 b, 1, by ring⟩

/-- **One branch** `x = y ^ N` beside a germ of order `n < N` on the axis adds `2 n - 1` to the
Milnor number. -/
theorem milnorNumber_mul_branch (hF : IsYRegular n F) (hn : 0 < n) (hN : n < N) (h1 : 1 < N)
    (hsq : Squarefree (F * (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0))) :
    milnorNumber (F * (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0)) + 1 =
      milnorNumber F + 2 * n := by
  have hB : IsYRegular N (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0) :=
    (isRootsOf_branchSystem h1).isYRegular
  have hG := hB.mul hF
  rw [mul_comm F] at hsq ⊢
  set B : convergentSeries := _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨-, -, hDG⟩ := finrank_quotient_partialDeriv
    (show IsYRegular (m + (l + 1) + 1) (B * F) by rwa [add_right_comm]) hsq
  obtain ⟨-, hfF, hDF⟩ := finrank_quotient_partialDeriv hF hsq.of_mul_right
  obtain ⟨hiB, hfB, -⟩ := finrank_quotient_partialDeriv hB hsq.of_mul_left
  obtain ⟨hiBF, hfBF, hBF⟩ := finrank_quotient_branch hF hN h1
  obtain ⟨hiBy, hfBy, hBy⟩ := finrank_quotient_branch (isYRegular_partialDeriv hB) m.lt_succ_self h1
  have hFB : Ideal.span {F, B} = Ideal.span {B, F} := Ideal.span_pair_comm
  -- along the branch
  have : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  have hBy0 : partialDeriv 1 B ≠ 0 := (isYRegular_partialDeriv hB).ne_zero
  obtain ⟨hfin1, h1'⟩ := finrank_quotient_pair_mul (h := B) (b := F) hBy0 hiB
  rw [hBy, hBF, ← span_pair_partialDeriv_mul B F] at h1'
  rw [← span_pair_partialDeriv_mul B F] at hfin1
  -- along the germ
  have : Module.Finite ℂ (convergentSeries ⧸ Ideal.span {F, B}) := hFB ▸ hfBF
  obtain ⟨hfin2, h2'⟩ := finrank_quotient_pair_mul (h := F) (b := partialDeriv 1 F)
    hB.ne_zero hiBF
  rw [hFB, hBF, hDF, mul_comm B (partialDeriv 1 F), ← span_pair_partialDeriv_mul F B,
    mul_comm F B] at h2'
  rw [mul_comm B (partialDeriv 1 F), ← span_pair_partialDeriv_mul F B, mul_comm F B] at hfin2
  have hinj : ∀ t, B ∣ t * partialDeriv 1 (B * F) → B ∣ t := fun t ht => by
    rw [partialDeriv_mul, mul_add, dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right B _) t),
      ← mul_assoc] at ht
    exact hiBy t (hiBF _ (by rwa [mul_right_comm]))
  obtain ⟨-, h3'⟩ := finrank_quotient_pair_mul (b := F) hB.ne_zero hinj
  rw [Ideal.span_pair_comm, hDG, h1', h2'] at h3'
  omega

/-- A staircase beside a series regular of order `n` in `y`. -/
theorem milnorNumber_mul_staircase : ∀ (Ns : List ℕ) {n : ℕ} {F : convergentSeries},
    IsYRegular n F → 0 < n → IsStaircase n Ns →
    Squarefree (F * (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod) →
    (milnorNumber
        (F * (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod) : ℤ) +
        Ns.length =
      milnorNumber F + 2 * n * Ns.length +
        ∑ i : Fin Ns.length, ∑ k ∈ Finset.univ.erase i, ((min (Ns.get i) (Ns.get k) : ℕ) : ℤ)
  | [], _, F, _, _, _, _ => by simp
  | N :: t, n, F, hF, hn, hN, hsq => by
    obtain ⟨h2, h1, ht⟩ := hN
    simp only [List.map_cons, List.prod_cons, ← mul_assoc] at hsq ⊢
    have hB : IsYRegular N (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0) :=
      (isRootsOf_branchSystem h1).isYRegular
    have ih := milnorNumber_mul_staircase t (hF.mul hB) (by omega) ht hsq
    have hone := milnorNumber_mul_branch hF hn (by omega) h1 hsq.of_mul_left
    have hmin : ∀ k : Fin t.length, min N (t.get k) = N := fun k =>
      min_eq_left (by have := ht.two_mul_lt _ (t.get_mem k); omega)
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib, min_self]
      at ih ⊢
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, min_self] at ih hmin ⊢
    simp only [fun k : Fin t.length => min_comm t[(k : ℕ)] N, hmin, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ih ⊢
    push_cast at ih ⊢
    zify at hone
    linarith

/-- **A staircase beside a germ**: the Milnor number in terms of the exponent sum of the braid. -/
theorem milnorNumber_toSeries_mul_staircase {n : ℕ} (W : Polynomial xSeries) (hW : W.Monic)
    (hn : W.natDegree = n) (hn0 : 0 < n) (S : RootSystem n) (hc : S.IsCentred)
    (hp : S.Parametrizes (germFun (toSeries W))) {β : Braid.BraidGroup n} (hβ : S.HasBraid β)
    (Ns : List ℕ) (hN : IsStaircase n Ns) {f : convergentSeries}
    (hf : f = toSeries W *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod)
    (hsq : Squarefree f) :
    (milnorNumber f : ℤ) + n + Ns.length - 1 =
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) + 2 * n * Ns.length +
        ∑ i : Fin Ns.length, ∑ k ∈ Finset.univ.erase i, ((min (Ns.get i) (Ns.get k) : ℕ) : ℤ) := by
  classical
  subst hf
  have hS := isSliceRoots_of_parametrizes hW hn (Associated.refl _) S hc hp
  have hres := hS.residue_eq_X_pow hc
  have hreg : IsYRegular n (toSeries W) := by
    refine ⟨fun j hj => ?_, ?_⟩ <;> rw [coeff_single_toSeries, hres, Polynomial.coeff_X_pow]
    · exact if_neg hj.ne
    · simp
  have he := hβ.exponentSum_mul_eq.trans (sum_analyticOrderNatAt_sub_eq_of_isYRegular
    (hreg.constantCoeff_eq_zero hn0) hsq.of_mul_left hreg S hc hp)
  rw [mul_left_cancel₀ (Int.natCast_ne_zero.2 S.N_pos.ne') he]
  linarith [milnorNumber_mul_staircase Ns hreg hn0 hN hsq]

end SkeinStructure.PlaneCurve
