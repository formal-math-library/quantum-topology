/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceRoots

/-!
# Roots of slices and zeros of germs

The roots of the slices of a monic polynomial over `ℂ{x}` whose residue is a power of `y` start
at the origin and are the zeros of its germ there.  In the other direction the roots of a germ
are roots of the slices of a monic polynomial associated with it.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.IsSliceRoots.parametrizes`
* `SkeinStructure.PlaneCurve.isSliceRoots_of_parametrizes`
-/

open Filter Metric
open scoped Topology
open SkeinStructure.PlaneGerm

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

variable {n : ℕ}

/-- The slice over the origin is the residue. -/
theorem slice_zero (P : Polynomial xSeries) :
    slice P 0 = (P.map xExpansion).map PowerSeries.constantCoeff := by
  ext j
  rw [coeff_slice, Polynomial.coeff_map, Polynomial.coeff_map, xEval, ← Prod.zero_eq_mk,
    germFun_apply_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [xExpansion]

/-- A system of roots of the slices of a polynomial with residue `y ^ n` is centred and consists
of the zeros of its germ near the origin. -/
theorem RootSystem.IsSliceRoots.parametrizes {S : RootSystem n} {P : Polynomial xSeries}
    (hS : S.IsSliceRoots P) (hn : 0 < n)
    (h0 : (P.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ n) :
    S.IsCentred ∧ S.Parametrizes (germFun (toSeries P)) := by
  obtain ⟨hP, hdeg, hroot⟩ := hS
  have hres : ∀ y : ℂ, (slice P 0).eval y = 0 ↔ y = 0 := fun y => by
    simp [slice_zero, h0, hn.ne']
  have hzero : (0 : ℂ) ^ S.N = 0 := zero_pow S.N_pos.ne'
  have hc : S.IsCentred := fun i => by
    have h := (hroot i).self_of_nhds
    rwa [hzero, hres] at h
  obtain ⟨δ, hδ⟩ := S.exists_isRadius
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 (eventually_all.2 hroot)
  set r := min δ ε
  have hrad : S.IsRadius r := hδ.mono S (lt_min hδ.pos hε) (min_le_left δ ε)
  refine ⟨hc, r, hrad, ?_⟩
  filter_upwards [eventually_germFun_toSeries P,
    (continuous_fst.tendsto' (0 : ℂ × ℂ) 0 rfl).eventually
      (ball_mem_nhds 0 (pow_pos hrad.pos S.N))] with p hp hx
  rw [hp]
  refine ⟨fun h => ?_, ?_⟩
  · rcases eq_or_ne p.1 0 with h1 | h1
    · refine ⟨⟨0, hn⟩, 0, mem_ball_self hrad.pos, Prod.ext (by rw [h1, hzero]) ?_⟩
      rw [h1, hres] at h
      rw [h, hc]
    · obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq p.1 S.N_pos
      have hTr : T ∈ ball (0 : ℂ) r := by
        rw [dist_zero_right, ← hT, norm_pow] at hx
        rw [mem_ball_zero_iff]
        exact lt_of_pow_lt_pow_left₀ S.N hrad.pos.le hx
      have hT0 : T ≠ 0 := fun e => h1 (by rw [← hT, e, hzero])
      suffices ∃ i, p.2 = S.root i T from
        this.elim fun i hi => ⟨i, T, hTr, Prod.ext hT.symm hi⟩
      by_contra hnot
      push Not at hnot
      have hmon := monic_slice hP (T ^ S.N)
      refine hmon.1.ne_zero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := Fin.cons p.2 fun i => S.root i T) ?_ ?_ ?_)
      · rw [Fin.cons_injective_iff]
        exact ⟨fun ⟨i, hi⟩ => hnot i hi.symm, fun i j => hrad.injective T hTr hT0 i j⟩
      · refine Fin.cases ?_ fun i => ?_
        · simpa [hT] using h
        · simpa using hball T (ball_subset_ball (min_le_right δ ε) hTr) i
      · rw [hmon.2, hdeg, Fintype.card_fin]
        exact n.lt_succ_self
  · rintro ⟨i, T, hT, rfl⟩
    exact hball T (ball_subset_ball (min_le_right δ ε) hT) i

/-- The roots of a germ are the roots of the slices of an associated monic polynomial of their
number. -/
theorem isSliceRoots_of_parametrizes {f : convergentSeries} {W : Polynomial xSeries}
    (hW : W.Monic) (hdeg : W.natDegree = n) (hf : Associated f (toSeries W))
    (S : RootSystem n) (hc : S.IsCentred) (hp : S.Parametrizes (germFun f)) :
    S.IsSliceRoots W := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨δ, hδ, hev⟩ := hp
  refine ⟨hW, hdeg, fun i => ?_⟩
  filter_upwards [(S.tendsto_point hc i).eventually (hev.and
    ((eventually_germFun_toSeries W).and (eventually_germFun_mul f u))),
    ball_mem_nhds (0 : ℂ) hδ.pos] with T h hT
  obtain ⟨hz, hs, hm⟩ := h
  have e : (slice W (T ^ S.N)).eval (S.root i T) = germFun (toSeries W) (S.point i T) := hs.symm
  rw [e, ← hu, hm, Pi.mul_apply, hz.2 ⟨i, T, hT, rfl⟩, zero_mul]

end SkeinStructure.PlaneCurve
