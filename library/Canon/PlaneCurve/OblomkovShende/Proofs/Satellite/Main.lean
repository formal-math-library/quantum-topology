/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinearProduct
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Milnor
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.TraceInvariance
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Link
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Milnor
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Pairing

/-!
# The braid of a germ times a staircase at a transverse axis

The link of a germ times a staircase is the closure of the braid at a transverse axis and that of
the satellite of the germ and the branches over the other axis.  So the evaluation of the first
closure is the sum, over the expansion of the closure of the braid of the germ, of the pairings
with the staircase.

## Main results

* `SkeinStructure.PlaneCurve.ev_closure_satellite`.
-/

open Filter Polynomial Braid
open scoped Topology Manifold
open SkeinStructure.PlaneGerm
open Homfly Homfly.FramedAnnulus
open SymmetricFunction (schur schurBasis)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries milnorNumber IsSingularityLink)

/-- The order of a difference of two powers. -/
theorem analyticOrderNatAt_pow_sub_pow {a b : ℕ} (h : a ≠ b) :
    analyticOrderNatAt (fun T : ℂ => T ^ a - T ^ b) 0 = min a b := by
  have key : ∀ (c d : ℕ) (ε : ℂ), ε ≠ 0 → c < d →
      analyticOrderAt (fun T : ℂ => ε * (T ^ c - T ^ d)) 0 = (c : ℕ∞) := fun c d ε hε hcd => by
    refine (analyticAt_const.mul ((analyticAt_id.pow c).sub (analyticAt_id.pow d))
      ).analyticOrderAt_eq_natCast.2 ⟨fun T => ε * (1 - T ^ (d - c)), by fun_prop,
        by simp [zero_pow (show d - c ≠ 0 by omega), hε], Eventually.of_forall fun T => ?_⟩
    simp only [sub_zero, smul_eq_mul]
    rw [show T ^ d = T ^ c * T ^ (d - c) by rw [← pow_add, Nat.add_sub_cancel' hcd.le]]
    ring
  rcases h.lt_or_gt with hlt | hlt
  · have h1 := key a b 1 one_ne_zero hlt
    simp only [one_mul] at h1
    rw [analyticOrderNatAt, h1, ENat.toNat_natCast, min_eq_left hlt.le]
  · have h1 := key b a (-1) (by norm_num) hlt
    simp only [neg_one_mul, neg_sub] at h1
    rw [analyticOrderNatAt, h1, ENat.toNat_natCast, min_eq_right hlt.le]

/-- The branches of a crossed staircase over the axis. -/
theorem crossedStaircase_eq_map (Ns : List ℕ) :
    crossedStaircase Ns = Polynomial.map xExpansion (∏ i : Fin Ns.length,
      (Polynomial.X - Polynomial.C (xVar ^ (Ns.get i - 1)) : Polynomial xSeries)) := by
  rw [Polynomial.map_prod, crossedStaircase, ← Fin.prod_univ_fun_getElem]
  simp [xExpansion_xVar]

/-- The powers of `T` are the roots of the slices of the crossed staircase. -/
theorem isSliceRoots_powerSystem {j : ℕ} (k : Fin j → ℕ) (hk : Function.Injective k) :
    (powerSystem k hk).IsSliceRoots
      (∏ i : Fin j, (Polynomial.X - Polynomial.C (xVar ^ k i)) : Polynomial xSeries) := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _, ?_, fun i => Germ.coe_eq.1 ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun i _ => natDegree_X_sub_C (xVar ^ k i)]
    simp
  · show ((fun T => (slice _ (T ^ (powerSystem k hk).N)).eval ((powerSystem k hk).root i T) :
      ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) = _
    rw [← eval₂_axisGerm (powerSystem k hk).N_pos, eval₂_finsetProd]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).trans rfl
    rw [eval₂_sub, eval₂_X, eval₂_C, map_pow, axisGerm_xVar, sub_eq_zero, ← Germ.coe_pow]
    refine congrArg _ (funext fun T => ?_)
    simp [powerSystem]

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- **The satellite.** At a transverse axis the evaluation of the closure of the braid of a germ
times a staircase is the expansion of that of the germ paired with the staircase. -/
theorem ev_closure_satellite {n m : ℕ} (W : Polynomial xSeries) (hW : W.Monic)
    (hn : W.natDegree = n) (hn0 : 0 < n) (S : RootSystem n) (hc : S.IsCentred)
    (hp : S.Parametrizes (germFun (toSeries W))) (w : List (Fin (n - 1) × Bool))
    (hw : S.HasBraid (BraidGroup.mk n (FreeGroup.mk w))) (a : YoungDiagram →₀ K)
    (ha : closure _ _ _ w = a.sum fun μ r => r • R.emb (schur K μ))
    (hcard : ∀ μ ∈ a.support, μ.cells.card = n) (Ns : List ℕ) (hN : IsStaircase n Ns)
    (u : ℂ × ℂ) (hu : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1) (S' : RootSystem m) (hc' : S'.IsCentred)
    (f : convergentSeries)
    (hf : f = toSeries W *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod)
    (hm : IsOrder f m) (hform : form f m u ≠ 0)
    (hp' : S'.Parametrizes (germFun f ∘ rotate u)) (w' : List (Fin (m - 1) × Bool))
    (hw' : S'.HasBraid (BraidGroup.mk m (FreeGroup.mk w'))) :
    R.ev (closure _ _ _ w') * ((v : K) * s) ^ m *
        (s : K) ^ Multiplicative.toAdd
          (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) =
      (s : K) ^ Multiplicative.toAdd
          (BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk w'))) *
        a.sum fun μ r => r * (s : K) ^ (2 * ((n.choose 2 : ℕ) : ℤ) - 2 * μ.contentSum) *
          R.read (pairingSeries μ Ns) := by
  classical
  -- the germ
  have hS := isSliceRoots_of_parametrizes hW hn (Associated.refl _) S hc hp
  have hres := hS.residue_eq_X_pow hc
  have hsq : Squarefree f := hf ▸ squarefree_toSeries_mul_staircase hS hres hN
  have hf0 : MvPowerSeries.constantCoeff f.1 = 0 := by
    obtain ⟨δ, hδ, hev⟩ := hp
    have h0 : germFun (toSeries W) 0 = 0 := hev.self_of_nhds.2
      ⟨⟨0, hn0⟩, 0, Metric.mem_ball_self hδ.pos,
        Prod.ext (zero_pow S.N_pos.ne').symm (hc _).symm⟩
    rw [germFun_apply_zero] at h0
    rw [hf, Subalgebra.coe_mul, map_mul, h0, zero_mul]
  obtain ⟨k, L, hL, -, -⟩ := exists_unique_singularityLink hf0 hsq
  obtain ⟨K₁, hK₁, hLK₁⟩ := exists_isClosure_equivalent hu hc' hp' hw' hL
  -- the branches over the other axis
  have hpos : ∀ i, 1 < Ns.get i := fun i => by
    have := hN.two_mul_lt _ (Ns.get_mem i); omega
  set k₁ : Fin Ns.length → ℕ := fun i => Ns.get i - 1 with hk₁
  have hk₁inj : Function.Injective k₁ := fun i i' h => hN.get_injective (by
    have := hpos i; have := hpos i'; simp only [hk₁] at h; omega)
  obtain ⟨γ, hγ⟩ := (powerSystem k₁ hk₁inj).exists_hasBraid
  obtain ⟨w₁, rfl⟩ := Homfly.LoopBands.exists_word γ
  have hγ' := hγ.powerSystem_succ (k' := Ns.get) (hk' := hN.get_injective)
    fun i => by have := hpos i; simp only [hk₁]; omega
  have hG : R.HasPattern (powerSystem k₁ hk₁inj) (symSeries (crossedStaircase Ns)) := by
    have hφ : Function.Injective fun i => (xVar ^ k₁ i : xSeries) := fun i i' h => hk₁inj (by
      have e := congrArg xExpansion h
      simp only [map_pow, xExpansion_xVar] at e
      have e' := congrArg (PowerSeries.coeff (k₁ i)) e
      simpa [PowerSeries.coeff_X_pow] using e')
    rw [crossedStaircase_eq_map]
    exact hasPattern_linearProduct R _ hφ _ (isSliceRoots_powerSystem k₁ hk₁inj)
  have hmon : (crossedStaircase Ns).Monic ∧ (crossedStaircase Ns).natDegree = Ns.length := by
    have h := isSliceRoots_powerSystem k₁ hk₁inj
    rw [crossedStaircase_eq_map]
    exact ⟨h.1.map _, (h.1.natDegree_map _).trans h.2.1⟩
  obtain ⟨K₂, hK₂, hLK₂⟩ := exists_isClosure_satellite hS hc hp hw hN hγ' hf hL
  rw [inv_mul_cancel_left] at hK₂
  obtain ⟨x, hx⟩ := Homfly.LoopBands.exists_word (garside (n + Ns.length) ^ 2 *
    (BraidGroup.shiftHom 0 (show 0 + n ≤ n + Ns.length by omega)
        ((garside n ^ 2)⁻¹ * BraidGroup.mk n (FreeGroup.mk w)) *
      BraidGroup.shiftHom n (le_refl (n + Ns.length))
        (BraidGroup.mk Ns.length (FreeGroup.mk w₁))))
  rw [← hx] at hK₂
  have hinv := zpow_mul_ev_closure_eq
    (by simpa [Units.val_inv_eq_inv_val] using R.s_sub_inv_ne_zero) R.v_sq_ne_one
    R.isUnknotEvaluation_ev w' x hK₁ hK₂ (hLK₁.symm.trans hLK₂)
  have hpair := ev_closure_pairing R w w₁ x a ha hcard (symSeries (crossedStaircase Ns))
    (fun l μ hμ => repr_coeff_symSeries_eq_zero _ hmon.1 l μ (hmon.2 ▸ hμ)) (hG w₁ hγ) hx
  -- the exponents
  set e := Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))
  set e' := Multiplicative.toAdd (BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk w')))
  set e'' := Multiplicative.toAdd
    (BraidGroup.exponentSum (n + Ns.length) (BraidGroup.mk _ (FreeGroup.mk x))) with he''
  have hμ' : e' = (milnorNumber f : ℤ) + m - 1 :=
    exponentSum_eq_milnorNumber hf0 hsq hm hform hu hc' hp' hw'
  have hμ := milnorNumber_toSeries_mul_staircase W hW hn hn0 S hc hp hw Ns hN hf hsq
  have hγexp := hγ.exponentSum_mul_eq
  simp only [show (powerSystem k₁ hk₁inj).N = 1 from rfl, Nat.cast_one, one_mul] at hγexp
  have hsum : ∑ i : Fin Ns.length, ∑ l ∈ Finset.univ.erase i,
        ((min (Ns.get i) (Ns.get l) : ℕ) : ℤ) =
      Multiplicative.toAdd (BraidGroup.exponentSum _ (BraidGroup.mk _ (FreeGroup.mk w₁))) +
        2 * ((Ns.length.choose 2 : ℕ) : ℤ) := by
    have hterm : ∀ i, ∀ l ∈ Finset.univ.erase i, ((min (Ns.get i) (Ns.get l) : ℕ) : ℤ) =
        (analyticOrderNatAt (fun T => (powerSystem k₁ hk₁inj).root i T -
          (powerSystem k₁ hk₁inj).root l T) 0 : ℤ) + 1 := fun i l hl => by
      have hne : k₁ i ≠ k₁ l := fun h => (Finset.ne_of_mem_erase hl).symm (hk₁inj h)
      show _ = (analyticOrderNatAt (fun T : ℂ => T ^ k₁ i - T ^ k₁ l) 0 : ℤ) + 1
      rw [analyticOrderNatAt_pow_sub_pow hne]
      have := hpos i
      have := hpos l
      simp only [hk₁]
      push_cast
      omega
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hterm i), hγexp]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hch := Nat.choose_two_right Ns.length
    have h2 : 2 * Ns.length.choose 2 = Ns.length * (Ns.length - 1) := by
      rw [hch, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    have h2' : (2 : ℤ) * ((Ns.length.choose 2 : ℕ) : ℤ) =
        (Ns.length : ℤ) * ((Ns.length - 1 : ℕ) : ℤ) := by exact_mod_cast h2
    linarith
  have hexp : e'' + m = e' + (n + Ns.length) := by
    have he : e'' = 2 * (((n + Ns.length).choose 2 : ℕ) : ℤ) + (-(2 * ((n.choose 2 : ℕ) : ℤ)) + e +
        Multiplicative.toAdd (BraidGroup.exponentSum _ (BraidGroup.mk _ (FreeGroup.mk w₁)))) := by
      rw [he'', hx, BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_mul,
        toAdd_exponentSum_fullTwist]
      rw [toAdd_exponentSum_shiftHom, toAdd_exponentSum_shiftHom]
      rw [BraidGroup.toAdd_exponentSum_mul, map_inv, toAdd_inv, toAdd_exponentSum_fullTwist]
    have hch : ∀ q : ℕ, 2 * ((q.choose 2 : ℕ) : ℤ) = (q : ℤ) * q - q := fun q => by
      have h2 : 2 * q.choose 2 + q = q * q := by
        rcases q with _ | q
        · rfl
        · rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
            Nat.add_sub_cancel]
          ring
      have h2' : (2 : ℤ) * ((q.choose 2 : ℕ) : ℤ) + q = (q : ℤ) * q := by exact_mod_cast h2
      linarith
    rw [hch, hch] at he
    rw [hch] at hsum
    push_cast at he
    linear_combination he - hμ - hμ' - hsum
  -- the two evaluations
  have hev : R.ev (closure _ _ _ w') * (v : K) ^ m =
      R.ev (closure _ _ _ x) * (v : K) ^ (n + Ns.length) := by
    refine mul_left_cancel₀ (zpow_ne_zero e' v.ne_zero) ?_
    rw [← mul_assoc, hinv, ← zpow_natCast, ← zpow_natCast, mul_right_comm, mul_comm (R.ev _),
      ← mul_assoc, ← zpow_add₀ v.ne_zero, ← zpow_add₀ v.ne_zero]
    congr 2
  simp only [pairingSeries]
  calc R.ev (closure _ _ _ w') * ((v : K) * s) ^ m * (s : K) ^ e
      = R.ev (closure _ _ _ x) * ((v : K) * s) ^ (n + Ns.length) * (s : K) ^ e *
          ((s : K) ^ m / (s : K) ^ (n + Ns.length)) := by
        rw [mul_pow, ← mul_assoc, hev, mul_pow]
        field_simp
    _ = _ := by
        rw [hpair, mul_right_comm]
        congr 1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ s.ne_zero, ← zpow_add₀ s.ne_zero]
        congr 1
        push_cast
        linarith

end SkeinStructure.PlaneCurve
