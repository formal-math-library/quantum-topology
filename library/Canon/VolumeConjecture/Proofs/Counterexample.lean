import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Braid.TrivialJonesComponents
import Canon.Lemmas.ColoredJones.OfLink
import Canon.VolumeConjecture.Proofs.Counterexample.Values
import Canon.VolumeConjecture.Proofs.SpecialCases

/-!
# The general volume conjecture, as we formalise it with a limit, fails in Lean for a cable

Let `K` be the two-strand cable, with one half twist, of the sum of two figure-eight knots.  At
`exp (2πi/N)` its coloured Jones polynomial grows like the value of the sum, which is the square of
the value of the figure-eight knot, when `N` is odd, and exponentially less when `N` is even.  So
`log |J_N(K; exp (2πi/N))| / N` has no limit, and the general volume conjecture of Murakami and
Murakami, as we read and formalise its printed form, fails in Lean: this reading asserts a limit for every knot.
`VolumeConjecture.generalVolumeConjecture` asserts an upper limit.

This counterexample was first published by Haibin Hang (arXiv:2611.09063).  It concerns the
extension to every knot.  Kashaev's volume conjecture, `VolumeConjecture.kashaevVolumeConjecture`,
is about hyperbolic knots, and the cable is not one, so that conjecture is not affected.

## Main results

* `ConjectureProofs.VolumeConjecture.exists_knot_not_tendsto`: such a knot exists.
* `ConjectureProofs.VolumeConjecture.not_generalVolumeConjecture_tendsto`: in Lean, not every knot
  satisfies our formal reading of the printed form of the general conjecture.
-/

open scoped Manifold
open Filter Topology

noncomputable section

namespace ConjectureProofs.VolumeConjecture

namespace Cable

/-- The cable is a knot of the sphere with the values `cableValue`, up to conjugation. -/
theorem exists_knot_cable :
    ∃ K : SphereKnot, ∀ N : ℕ,
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K N) = starRingEnd ℂ (cableValue N) := by
  have hcard : Braid.ClosedBraid.numCycles
      (Braid.strandPerm (cableWord 5 sumWord)) = 1 := by
    have hreach : ∀ l : Fin (5 * 2),
        (Braid.strandPerm (cableWord 5 sumWord)).SameCycle 0 l := fun l => by
      obtain ⟨j, hj⟩ := (by decide +kernel : ∀ l : Fin (5 * 2), ∃ j : Fin 10,
        (Braid.strandPerm (cableWord 5 sumWord) ^ (j : ℕ)) 0 = l) l
      exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact hj⟩
    rw [Braid.ClosedBraid.numCycles, Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext k
    rw [Braid.ClosedBraid.cycleMins, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => le_antisymm (h.2 0 (hreach k).symm) (Fin.zero_le _), ?_⟩
    rintro rfl
    exact ⟨Finset.mem_univ _, fun j _ => Fin.zero_le _⟩
  obtain ⟨L, hL⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card (cableWord 5 sumWord)
    ((Braid.card_component_closureDiagram _).trans hcard)
  exact ⟨L.toSphere, fun N => ColoredJones.eval₂_exp_ofLink (k := 0)
    (Braid.ClosedBraid.isClosure_of_isClosedBraid hL) (Knot.Link.IsotopicB.refl _) N N⟩

/-- Polynomial factors do not change an exponential rate. -/
theorem tendsto_log_natCast_div : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- An exponential beats the eighth power. -/
theorem eventually_pow_mul_exp_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 132 * (N : ℝ) ^ 8 * Real.exp (-(ε * N)) ≤ 1 / 2 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 : ℝ) ε hε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 132
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with N hN
  simp only [Function.comp_apply] at hN
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul] at hN
  linarith

end Cable

open Cable in
/-- There is a knot whose values at the roots of unity, from some index on, are either zero
infinitely often or have logarithms without a growth rate. -/
theorem exists_knot_not_tendsto :
    ∃ K : SphereKnot,
      ¬ ((∀ᶠ N : ℕ in atTop,
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K N) ≠ 0) ∧
        ∃ L : ℝ,
          Tendsto
            (fun N : ℕ =>
              Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                  (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K N)‖ / N)
            atTop (𝓝 L)) := by
  obtain ⟨K, hK⟩ := exists_knot_cable
  refine ⟨K, ?_⟩
  simp only [hK, RCLike.norm_conj, map_ne_zero]
  rintro ⟨h0, L, hL⟩
  obtain ⟨ε, hε, hev⟩ := exists_eval_cable_bounds
  have hrate : Tendsto (fun N : ℕ => 2 * (Real.log (diagSum N) / N)) atTop (𝓝 (2 * rate)) :=
    tendsto_log_diagSum.const_mul 2
  have hdiag : ∀ N : ℕ, 0 < N → 0 < diagSum N := fun N hN =>
    zero_lt_one.trans_le (one_le_diagSum hN)
  -- the odd indices
  have hlow : 2 * rate ≤ L := by
    have hφ : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => by rw [id]; omega) tendsto_id
    have hlim : Tendsto (fun N : ℕ => 2 * (Real.log (diagSum N) / N) + Real.log (1 / 2) / N)
        atTop (𝓝 (2 * rate + 0)) :=
      hrate.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at hlim
    refine le_of_tendsto_of_tendsto (hlim.comp hφ) (hL.comp hφ) ?_
    filter_upwards [hφ.eventually hev, hφ.eventually (eventually_pow_mul_exp_le hε)] with m hm he
    have hN : 0 < 2 * m + 1 := Nat.succ_pos _
    have hM := hdiag _ hN
    simp only [Function.comp_apply]
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [show 2 * Real.log (diagSum (2 * m + 1)) + Real.log (1 / 2) =
      Real.log (1 / 2 * diagSum (2 * m + 1) ^ 2) by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring]
    refine Real.log_le_log (by positivity) (le_trans ?_ (hm.2 ⟨m, rfl⟩))
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  -- the even indices
  have hhigh : L ≤ 2 * rate - ε := by
    have hφ : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by rw [id]; omega) tendsto_id
    have hlim : Tendsto (fun N : ℕ => 2 * (Real.log (diagSum N) / N) +
        (Real.log 132 / N + 8 * (Real.log N / N)) - ε) atTop (𝓝 (2 * rate + (0 + 8 * 0) - ε)) :=
      (hrate.add ((tendsto_const_div_atTop_nhds_zero_nat _).add
        (tendsto_log_natCast_div.const_mul 8))).sub_const ε
    rw [mul_zero, add_zero, add_zero] at hlim
    refine le_of_tendsto_of_tendsto (hL.comp hφ) (hlim.comp hφ) ?_
    filter_upwards [hφ.eventually hev, hφ.eventually h0, hφ.eventually (eventually_gt_atTop 0)]
      with m hm hne hN
    have hM := hdiag _ hN
    have hNr : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast hN
    simp only [Function.comp_apply]
    have hlog := Real.log_le_log (norm_pos_iff.2 hne) (hm.1 ⟨m, by omega⟩)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_pow] at hlog
    calc Real.log ‖cableValue (2 * m)‖ / ((2 * m : ℕ) : ℝ)
        ≤ (Real.log 132 + ((8 : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) +
            (-(ε * ((2 * m : ℕ) : ℝ)) + ((2 : ℕ) : ℝ) * Real.log (diagSum (2 * m)))) /
              ((2 * m : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog hNr.le
      _ = _ := by
          field_simp
          ring
  linarith

/-- **The general volume conjecture, as we read and formalise its printed form, fails in Lean**: `HoldsFor K` asserts, for the knot `K`,
that the sequence of logarithms has a limit, and it fails for some knot.  Haibin Hang
(arXiv:2611.09063) published this first.  The knot is not hyperbolic, so Kashaev's volume conjecture
is not affected. -/
theorem not_generalVolumeConjecture_tendsto : ¬ ∀ K : SphereKnot, HoldsFor K := fun h => by
  obtain ⟨K, hK⟩ := exists_knot_not_tendsto
  obtain ⟨h0, L, hL, -⟩ := h K
  exact hK ⟨h0, L, hL⟩

end ConjectureProofs.VolumeConjecture

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
