/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.Lemmas.SkeinStructure.PlaneGerm.Colength
import Canon.Lemmas.SkeinStructure.PlaneGerm.YRegular
import Canon.PlaneCurve.OblomkovShende.Proofs.Eval

/-!
# Blowing up and splitting a Weierstrass polynomial

A germ of order `n` whose tangent cone avoids the axis `x = 0` is, up to a unit, the blow-down
`x ^ n W(x, y / x)` of a monic polynomial `W` of degree `n`.  Round each of the points of `W` on
the exceptional axis lies one monic factor of `W`, by Weierstrass' division and its uniqueness.

## Main results

* `SkeinStructure.PlaneCurve.exists_scaleRoots`: the polynomial after the blow-up.
* `SkeinStructure.PlaneCurve.exists_splitting`: one factor for every point.
-/

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve PlaneGerm
open MvPowerSeries (coeff)

/-- Weierstrass' division is unique. -/
theorem eq_zero_of_toSeries_eq_mul {g q : convergentSeries} {k : ℕ} (hg : IsYRegular k g)
    {r : Polynomial xSeries} (hr : r.degree < k) (h : toSeries r = q * g) : r = 0 := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · rw [zero_mul] at h
    ext j : 1
    refine Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_))
    by_cases hd : d 1 = 0
    · have e := congrArg (coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 j))
        (congrArg Subtype.val h)
      rw [coeff_toSeries] at e
      rw [eq_single_zero hd]
      simpa using e
    · rw [(r.coeff j).2 d hd]
      simp
  · obtain ⟨a, j, q', hq', rfl⟩ := exists_pow_mul_isYRegular hq
    have e := congrArg (coeff (Finsupp.single 0 a + Finsupp.single 1 (j + k)))
      (congrArg Subtype.val h)
    rw [mul_assoc, Subalgebra.coe_mul, coe_X_pow, MvPowerSeries.coeff_monomial_mul,
      if_pos le_self_add, add_tsub_cancel_left, one_mul, coeff_toSeries,
      show (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 (j + k) : Fin 2 →₀ ℕ) 1 = j + k by simp,
      Polynomial.coeff_eq_zero_of_degree_lt (n := j + k)
        (hr.trans_le (Nat.cast_le.2 (Nat.le_add_left k j)))] at e
    exact absurd (e.symm.trans (by simp)) (hq'.mul hg).2

/-- The value of a series in `x` at the origin. -/
abbrev xConstant : xSeries →+* ℂ := PowerSeries.constantCoeff.comp xExpansion

/-- The value at the origin is the constant coefficient. -/
theorem xConstant_apply (a : xSeries) : xConstant a = coeff 0 a.1.1 := by
  simp [xExpansion, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The value at the origin of a constant. -/
theorem xConstant_algebraMap (c : ℂ) : xConstant (algebraMap ℂ xSeries c) = c := by
  rw [xConstant_apply]
  simp [MvPowerSeries.algebraMap_apply]

/-- A monic polynomial dividing as a series divides as a polynomial. -/
theorem dvd_of_toSeries_dvd {Q W : Polynomial xSeries} (hQ : Q.Monic)
    (hreg : IsYRegular Q.natDegree (toSeries Q)) (h : toSeries Q ∣ toSeries W) : Q ∣ W := by
  obtain ⟨q, hq⟩ := h
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ]
  refine eq_zero_of_toSeries_eq_mul hreg ?_ (q := q - toSeries (W /ₘ Q)) ?_
  · exact (Polynomial.degree_modByMonic_lt W hQ).trans_le Polynomial.degree_le_natDegree
  · rw [Polynomial.modByMonic_eq_sub_mul_div W, map_sub, map_mul, hq]
    ring

/-- The factor of a monic polynomial round one of its points. -/
theorem exists_factor (W : Polynomial xSeries) (c : ℂ) (m : ℕ) (R : Polynomial ℂ)
    (hR : R.eval c ≠ 0) (h : W.map xConstant = (Polynomial.X - Polynomial.C c) ^ m * R) :
    ∃ P, P ∣ W ∧ P.Monic ∧ P.map xConstant = (Polynomial.X - Polynomial.C c) ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_dvd W, Polynomial.monic_one, by simp⟩
  set a := algebraMap ℂ xSeries c with ha
  set V := W.comp (Polynomial.X + Polynomial.C a) with hV
  have hVmap : V.map xConstant = Polynomial.X ^ m * R.comp (Polynomial.X + Polynomial.C c) := by
    rw [hV, Polynomial.map_comp, h, Polynomial.mul_comp, Polynomial.pow_comp]
    simp [ha, xConstant_algebraMap]
  have hcoeff : ∀ (U : Polynomial xSeries) j,
      coeff (Finsupp.single 1 j) (toSeries U).1 = (U.map xConstant).coeff j := fun U j => by
    rw [coeff_toSeries, Polynomial.coeff_map, xConstant_apply]
    simp
  have hreg : IsYRegular m (toSeries V) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hcoeff V, hVmap, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    · rw [hcoeff V, hVmap, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero]
      simpa using hR
  obtain ⟨Q, hQ, hdeg, hlow, hass⟩ := exists_weierstrass hreg
  have hQmap : Q.map xConstant = Polynomial.X ^ m := by
    ext j
    rw [Polynomial.coeff_map, xConstant_apply, Polynomial.coeff_X_pow]
    rcases lt_trichotomy j m with hj | rfl | hj
    · rw [if_neg hj.ne, hlow j hj]
    · rw [if_pos rfl, ← hdeg, hQ.coeff_natDegree]
      simp
    · rw [if_neg hj.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hj)]
      simp
  have hQreg : IsYRegular Q.natDegree (toSeries Q) :=
    isYRegular_toSeries_of_coeff_eq_zero hQ rfl (hdeg ▸ hlow)
  obtain ⟨q, hq⟩ := dvd_of_toSeries_dvd hQ hQreg hass.symm.dvd
  refine ⟨Q.comp (Polynomial.X - Polynomial.C a),
    ⟨q.comp (Polynomial.X - Polynomial.C a), ?_⟩,
    hQ.comp (Polynomial.monic_X_sub_C a) (by simp), ?_⟩
  · rw [← Polynomial.mul_comp, ← hq, hV, Polynomial.comp_assoc]
    simp
  · rw [Polynomial.map_comp, hQmap, Polynomial.pow_comp]
    simp [ha, xConstant_algebraMap]

/-- **A monic polynomial splits by its points on the axis.** -/
theorem exists_splitting (W : Polynomial xSeries) (hW : W.Monic) (T : Finset ℂ) (k : ℂ → ℕ)
    (hT : W.map (PowerSeries.constantCoeff.comp xExpansion) =
      ∏ c ∈ T, (Polynomial.X - Polynomial.C c) ^ k c) :
    ∃ P : ℂ → Polynomial xSeries, W = ∏ c ∈ T, P c ∧ ∀ c ∈ T, (P c).Monic ∧
      (P c).map (PowerSeries.constantCoeff.comp xExpansion) =
        (Polynomial.X - Polynomial.C c) ^ k c := by
  classical
  induction T using Finset.induction generalizing W with
  | empty =>
    refine ⟨fun _ => 1, ?_, by simp⟩
    rw [Finset.prod_empty, ← hW.natDegree_eq_zero, ← hW.natDegree_map
      (PowerSeries.constantCoeff.comp xExpansion), hT]
    simp
  | insert c T hc ih =>
    rw [Finset.prod_insert hc] at hT
    obtain ⟨P₀, ⟨V, hV⟩, hP₀, hP₀'⟩ := exists_factor W c (k c) _ (by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro b hb
      rw [Polynomial.eval_pow]
      refine pow_ne_zero _ ?_
      simpa [sub_eq_zero] using fun h : c = b => hc (h ▸ hb)) hT
    have hVmap : V.map xConstant = ∏ b ∈ T, (Polynomial.X - Polynomial.C b) ^ k b := by
      refine mul_left_cancel₀ (pow_ne_zero (k c) (Polynomial.X_sub_C_ne_zero c)) ?_
      rw [← hP₀', ← Polynomial.map_mul, ← hV, hP₀']
      exact hT
    obtain ⟨P, hP, hP'⟩ := ih V (hP₀.of_mul_monic_left (hV ▸ hW)) hVmap
    refine ⟨Function.update P c P₀, ?_, ?_⟩
    · rw [Finset.prod_insert hc, Function.update_self,
        Finset.prod_congr rfl fun b hb => Function.update_of_ne (ne_of_mem_of_not_mem hb hc) _ _,
        ← hP, hV]
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [Function.update_self]
        exact ⟨hP₀, hP₀'⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hb hc)]
        exact hP' b hb

/-- **A germ of order `n` after the blow-up**: up to a unit it is the blow-down of a monic
polynomial of degree `n`. -/
theorem exists_scaleRoots {f : convergentSeries} {n : ℕ} (hn : IsOrder f n)
    (hy : form f n (0, 1) ≠ 0) :
    ∃ W : Polynomial xSeries, W.Monic ∧ W.natDegree = n ∧
      Associated f (toSeries (W.scaleRoots xVar)) := by
  classical
  have hreg : IsYRegular n f := by
    refine ⟨fun j hj => hn.1 _ (by simpa using hj), fun h => hy ?_⟩
    rw [form, Finset.sum_eq_single 0 (fun i _ hi => by simp [zero_pow hi]) (by simp)]
    simp [pairIndex, h]
  obtain ⟨W₀, hW₀, hdeg, -, u, hu⟩ := exists_weierstrass hreg
  have hdvd : ∀ j, ∃ b, W₀.coeff j = xVar ^ (n - j) * b := fun j => by
    have h : W₀.coeff j ∈ LinearMap.ker (lowCoeffs (n - j)) := funext fun i => by
      have hi := i.2
      have e := coeff_toSeries W₀ (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 j)
      rw [← hu, Subalgebra.coe_mul, MvPowerSeries.coeff_mul,
        Finset.sum_eq_zero fun p hp => ?_] at e
      · simpa [lowCoeffs_apply] using e.symm
      · rw [Finset.mem_antidiagonal] at hp
        have e0 : p.1 0 + p.2 0 = i := by simpa using DFunLike.congr_fun hp 0
        have e1 : p.1 1 + p.2 1 = j := by simpa using DFunLike.congr_fun hp 1
        rw [hn.1 p.1 (by omega), zero_mul]
    rw [ker_lowCoeffs, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at h
    exact h
  choose b hb using hdvd
  set W := Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.monomial j (b j)
  have hlt : (∑ j ∈ Finset.range n, Polynomial.monomial j (b j)).degree < n :=
    (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2
      fun j hj => (Polynomial.degree_monomial_le _ _).trans_lt
        (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj)))
  have hWm : W.Monic := Polynomial.monic_X_pow_add hlt
  have hWdeg : W.natDegree = n := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  refine ⟨W, hWm, hWdeg, u, ?_⟩
  rw [hu]
  refine congrArg _ (Polynomial.ext fun j => ?_)
  rw [Polynomial.coeff_scaleRoots, hWdeg, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [if_neg hj.ne, if_pos hj, zero_add, hb j, mul_comm]
  · simp [← hdeg, hW₀.coeff_natDegree]
  · simp [hj.ne', hj.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hj)]

end SkeinStructure.PlaneCurve
