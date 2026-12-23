/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.ContentSumLower
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.IdealCoordinates
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinearProduct
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SmoothBranches
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Puiseux
import Canon.PlaneCurve.OblomkovShende.Proofs.Pairing.Formula
import Canon.PlaneCurve.OblomkovShende.Proofs.Pairing.Meridian
import Canon.PlaneCurve.OblomkovShende.Proofs.Pairing.Spanning
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Main

/-!
# The pattern of a distinguished polynomial from the staircases

The evaluations of the links of `W` times all staircases determine the coordinates of the closure
of the braid of `W` in the closed idempotents: both are read by the pairing, which is
nondegenerate.

## Main results

* `SkeinStructure.PlaneCurve.hasPattern_of_hasLinkLaw`.
-/

open Polynomial Braid Homfly Homfly.FramedAnnulus
open SkeinStructure.PlaneGerm
open SymmetricFunction (schur)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

/-- The staircase over `ℂ{x}`. -/
theorem toSeries_staircase (Ns : List ℕ) :
    toSeries (Ns.map fun N => (Polynomial.X : Polynomial xSeries) ^ N - Polynomial.C xVar).prod =
        (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod ∧
      (Ns.map fun N => (Polynomial.X : Polynomial xSeries) ^ N - Polynomial.C xVar).prod.map
        xExpansion = staircase Ns := by
  constructor
  · rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun N _ => ?_)
    simp only [Function.comp_apply, map_sub, map_pow, toSeries, Polynomial.aeval_X,
      Polynomial.aeval_C]
    rfl
  · rw [← Polynomial.coe_mapRingHom, map_list_prod, List.map_map, staircase]
    refine congrArg List.prod (List.map_congr_left fun N _ => ?_)
    simp [xExpansion_xVar]

/-- A staircase is monic and distinguished. -/
theorem staircase_distinguished : ∀ {n : ℕ} {Ns : List ℕ}, IsStaircase n Ns →
    (staircase Ns).Monic ∧
      (staircase Ns).map PowerSeries.constantCoeff = Polynomial.X ^ Ns.sum
  | _, [], _ => ⟨by simp [staircase], by simp [staircase]⟩
  | n, N :: t, h => by
    obtain ⟨hm, hd⟩ := staircase_distinguished h.2.2
    have e : staircase (N :: t) =
        (Polynomial.X ^ N - Polynomial.C PowerSeries.X) * staircase t := by
      simp [staircase]
    refine ⟨e ▸ (Polynomial.monic_X_pow_sub_C _ (by have := h.1; omega)).mul hm, ?_⟩
    rw [e, Polynomial.map_mul, hd]
    simp [pow_add]

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- Reading a power of `Q`. -/
theorem SkeinReading.read_X_pow (k : ℕ) :
    R.read (PowerSeries.X ^ k) = (s : K) ^ (-2 * (k : ℤ)) := by
  rw [map_pow, R.read_X, ← zpow_natCast, ← zpow_mul]

/-- **The pattern from the staircases.** -/
theorem hasPattern_of_hasLinkLaw (W : Polynomial xSeries) (hW : W.Monic) {n : ℕ}
    (hn : W.natDegree = n)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ n)
    (S : RootSystem n) (hc : S.IsCentred) (hp : S.Parametrizes (germFun (toSeries W)))
    (hsq : ∀ Ns, IsStaircase n Ns → Squarefree (toSeries W *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod))
    (hpos : 0 < n)
    (h : ∀ Ns, IsStaircase n Ns → R.HasLinkLaw (toSeries W *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod)) :
    R.HasPattern S (symSeries (W.map xExpansion)) := by
  classical
  intro w hw
  set e := Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))
  set M : ℕ := n.choose 2
  set G := symSeries (W.map xExpansion)
  set X : YoungDiagram → K :=
    fun μ => R.read (PowerSeries.map (Int.castRingHom _) (schurSeries μ G)) with hX
  obtain ⟨a, ha, haw⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1
    (R.closure_mem_span n w)
  have hsum : closure _ _ _ w = a.sum fun μ r => r • R.emb (schur K μ) := by
    rw [← haw, Finsupp.linearCombination_apply]
  have hcard : ∀ μ ∈ a.support, μ.cells.card = n := fun μ hμ =>
    (Finsupp.mem_supported K a).1 ha hμ
  let d : YoungDiagram →₀ K := Finsupp.onFinset (YoungDiagram.ofCard n)
    (fun μ => if μ.cells.card = n then
      (a μ - (s : K) ^ e * X μ) * (s : K) ^ (2 * (M : ℤ) - 2 * μ.contentSum) else 0)
    fun μ hμ => YoungDiagram.mem_ofCard.2 (by by_contra hne; exact hμ (if_neg hne))
  have hd : d = 0 := by
    have hdcard : ∀ μ ∈ d.support, μ.cells.card = n := fun μ hμ => by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hμ (if_neg hne)
    refine eq_zero_of_forall_schur R n d hdcard
      (forall_schur_of_forall_staircase R n d fun Ns hNs => ?_)
    obtain ⟨hstair, hmap⟩ := toSeries_staircase Ns
    obtain ⟨hsm, hsd⟩ := staircase_distinguished hNs
    set F := toSeries W *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod with hF
    have hF0 : MvPowerSeries.constantCoeff F.1 = 0 := by
      rw [hF, Subalgebra.coe_mul, map_mul, constantCoeff_toSeries_eq_zero hpos h0, zero_mul]
    obtain ⟨m, u, S', hm, hform, hu, hc', hp', -⟩ :=
      exists_rootSystem_parametrizes hF0 (hsq Ns hNs)
    obtain ⟨β', hβ'⟩ := S'.exists_hasBraid
    obtain ⟨w', rfl⟩ := AnnulusLoop.exists_word β'
    have law := h Ns hNs m u S' hm hu hform hc' hp' w' hβ'
    have sat := ev_closure_satellite R W hW hn hpos S hc hp w hw a hsum hcard Ns hNs u hu S' hc'
      F hF hm hform hp' w' hβ'
    rw [law, mul_assoc, mul_right_inj' (zpow_ne_zero _ s.ne_zero)] at sat
    -- the series of the germ by the pairing
    set P :=
      (Ns.map fun N => (Polynomial.X : Polynomial xSeries) ^ N - Polynomial.C xVar).prod with hP
    have hPm : (P.map xExpansion).Monic := hmap ▸ hsm
    have hP0 : P.Monic := by
      refine List.prod_induction _ (fun _ _ => Monic.mul) monic_one fun q hq => ?_
      obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hq
      exact Polynomial.monic_X_pow_sub_C _ (Nat.one_le_iff_ne_zero.1 (hNs.one_lt N hN).le)
    have hdist : ((W * P).map xExpansion).map PowerSeries.constantCoeff =
        Polynomial.X ^ (W * P).natDegree := by
      have hdeg : P.natDegree = Ns.sum := by
        have := congrArg Polynomial.natDegree hsd
        rw [← hmap, (hP0.map xExpansion).natDegree_map, hP0.natDegree_map,
          Polynomial.natDegree_X_pow] at this
        exact this
      rw [Polynomial.map_mul, Polynomial.map_mul, h0, hmap, hsd, hW.natDegree_mul hP0, hn, hdeg,
        pow_add]
    have hZ : germSeries F = evalSeries (symSeries (W.map xExpansion * staircase Ns)) := by
      rw [hF, ← hstair, ← map_mul, germSeries_toSeries (W * P) (hW.mul hP0) hdist,
        Polynomial.map_mul, hmap]
    have P1 := congrArg R.read (evalSeries_mul_staircase n (W.map xExpansion) (hW.map _) h0 Ns hNs)
    rw [map_mul, R.read_X_pow, finsum_eq_sum_of_support_subset (s := YoungDiagram.ofCard n) _
      (fun μ hμ => YoungDiagram.mem_ofCard.2 (by by_contra hne; exact hμ (if_neg hne))),
      map_sum, ← hZ] at P1
    have P1' : R.read (germSeries F) = ∑ μ ∈ YoungDiagram.ofCard n,
        (s : K) ^ (2 * (M : ℤ) - 2 * μ.contentSum) * X μ * R.read (pairingSeries μ Ns) := by
      have hne : ((s : K) ^ (-2 * ((2 * M : ℕ) : ℤ))) ≠ 0 := zpow_ne_zero _ s.ne_zero
      refine mul_left_cancel₀ hne (P1.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [if_pos (YoungDiagram.mem_ofCard.1 hμ), map_mul, map_mul, R.read_X_pow, hX, ← mul_assoc,
        ← mul_assoc, ← zpow_add₀ s.ne_zero]
      congr 3
      have hle : 0 ≤ ((n.choose 2 : ℕ) : ℤ) + μ.contentSum := by
        have := neg_contentSum_le μ
        rw [show μ.cells.card = n from YoungDiagram.mem_ofCard.1 hμ] at this
        omega
      rw [Int.toNat_of_nonneg hle]
      push_cast
      ring
    rw [P1', Finsupp.sum_of_support_subset a (fun μ hμ => YoungDiagram.mem_ofCard.2 (hcard μ hμ))
      _ (fun μ _ => by simp), Finset.sum_mul] at sat
    rw [Finsupp.onFinset_sum _ fun μ => zero_mul _]
    refine (Eq.trans ?_ (Finset.sum_sub_distrib _ _)).trans (sub_eq_zero.2 sat.symm)
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [if_pos (YoungDiagram.mem_ofCard.1 hμ)]
    ring
  rw [hsum, Finsupp.sum_of_support_subset a
      (fun μ hμ => YoungDiagram.mem_ofCard.2 (hcard μ hμ)) _ (fun μ _ => by simp),
    R.pattern_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have := DFunLike.congr_fun hd μ
  simp only [d, Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply,
    if_pos (YoungDiagram.mem_ofCard.1 hμ)] at this
  rw [(sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (zpow_ne_zero _ s.ne_zero))), smul_smul]

end SkeinStructure.PlaneCurve
