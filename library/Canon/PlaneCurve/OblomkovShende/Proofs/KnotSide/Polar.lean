/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RotateSeries
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.YRegular

/-!
# The orders of the differences of the roots and the Milnor number

For a reduced germ `f` regular of order `n` in `y` the orders of the differences of the roots add
up to `N` times the colength of `(f, f_y)`.  Along a branch of the polar curve `f_y = 0` the order
of `f` exceeds that of `f_x` by that of `x`, so by additivity over the irreducible factors of `f_y`
this colength is the Milnor number plus `n - 1` (Teissier).

## Main results

* `SkeinStructure.PlaneCurve.finrank_add_of_dvd_partialDeriv`: Teissier's lemma on the polar
  curve.
* `SkeinStructure.PlaneCurve.sum_analyticOrderNatAt_sub_eq_of_isYRegular`: the sum of the orders.
* `SkeinStructure.PlaneCurve.sum_analyticOrderNatAt_sub_eq`: the sum in unitary coordinates off
  the tangent cone.
-/

open MvPowerSeries Filter Module
open scoped Topology

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve PlaneGerm

variable {F g : convergentSeries} {n k : ℕ}

/-- The form of degree `k` at `(0, 1)` is the coefficient of `y ^ k`. -/
theorem form_axis (g : convergentSeries) (k : ℕ) :
    form g k (0, 1) = coeff (Finsupp.single (1 : Fin 2) k) g.1 := by
  rw [form, Finset.sum_eq_single 0 (fun i _ hi => by simp [zero_pow hi]) (by simp)]
  simp [pairIndex]

/-- The parametrisation only depends on the germ of the function. -/
theorem RootSystem.Parametrizes.congr {m : ℕ} {S : RootSystem m} {G G' : ℂ × ℂ → ℂ}
    (h : S.Parametrizes G) (hG : G' =ᶠ[𝓝 0] G) : S.Parametrizes G' := by
  obtain ⟨δ, hδ, hev⟩ := h
  exact ⟨δ, hδ, (hev.and hG).mono fun p hp => by rw [hp.2]; exact hp.1⟩

namespace RootSystem

variable {m : ℕ} {S : RootSystem m}

/-- The chain rule along a root over `x = T ^ N`. -/
theorem hasDerivAt_along (hc : S.IsCentred) (F : convergentSeries) (i : Fin m) :
    ∀ᶠ T in 𝓝 0, HasDerivAt (S.along F i)
      (S.along (partialDeriv 0 F) i T * (S.N * T ^ (S.N - 1)) +
        S.along (partialDeriv 1 F) i T * deriv (S.root i) T) T := by
  obtain ⟨R, hR, hF⟩ := exists_convergesOn F
  filter_upwards [(S.tendsto_point hc i).eventually (Metric.ball_mem_nhds 0 hR),
    (S.analyticAt i).eventually_analyticAt] with T hT hA
  have h := (hasFDerivAt_germFun hF (mem_ball_zero_iff.1 hT)).comp_hasDerivAt T
    ((hasDerivAt_pow S.N T).prodMk hA.differentiableAt.hasDerivAt)
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h
  exact h

/-- Along a root of the polar curve the order of `F` exceeds that of `F_x` by the order of `x`. -/
theorem along_polar (hc : S.IsCentred) (hF0 : constantCoeff F.1 = 0) (i : Fin m)
    (hy : ∀ᶠ T in 𝓝 0, S.along (partialDeriv 1 F) i T = 0)
    (hne : ∀ᶠ T in 𝓝[≠] 0, S.along F i T ≠ 0) :
    (∀ᶠ T in 𝓝[≠] 0, S.along (partialDeriv 0 F) i T ≠ 0) ∧
      analyticOrderNatAt (S.along F i) 0 =
        analyticOrderNatAt (S.along (partialDeriv 0 F) i) 0 + S.N := by
  have hφ := S.analyticAt_along hc F i
  have hψ := S.analyticAt_along hc (partialDeriv 0 F) i
  have hφ0 : S.along F i 0 = 0 := by
    rw [along, show S.point i 0 = 0 from Prod.ext (zero_pow S.N_pos.ne') (hc i),
      germFun_apply_zero, hF0]
  have hq : AnalyticAt ℂ (fun T : ℂ => (S.N : ℂ) * T ^ (S.N - 1)) 0 := by fun_prop
  have hqord : analyticOrderAt (fun T : ℂ => (S.N : ℂ) * T ^ (S.N - 1)) 0 =
      ((S.N - 1 : ℕ) : ℕ∞) :=
    hq.analyticOrderAt_eq_natCast.2 ⟨fun _ => S.N, analyticAt_const,
      Nat.cast_ne_zero.2 S.N_pos.ne', Eventually.of_forall fun T => by simp [mul_comm]⟩
  have heq : deriv (S.along F i) =ᶠ[𝓝 0]
      (fun T : ℂ => (S.N : ℂ) * T ^ (S.N - 1)) * S.along (partialDeriv 0 F) i := by
    filter_upwards [hasDerivAt_along hc F i, hy] with T h1 h2
    rw [h1.deriv, h2, zero_mul, add_zero, mul_comm]
    rfl
  have h1 : analyticOrderAt (deriv (S.along F i)) 0 + 1 = analyticOrderAt (S.along F i) 0 := by
    simpa [hφ0] using hφ.analyticOrderAt_deriv_add_one
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hq hψ, hqord] at h1
  have htop : analyticOrderAt (S.along F i) 0 ≠ ⊤ := fun h => by
    obtain ⟨T, h2, h3⟩ := (hne.and (nhdsWithin_le_nhds (analyticOrderAt_eq_top.1 h))).exists
    exact h2 h3
  have htop' : analyticOrderAt (S.along (partialDeriv 0 F) i) 0 ≠ ⊤ := fun h => htop (by
    rw [← h1, h, add_top, top_add])
  refine ⟨hψ.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    fun h => htop' (analyticOrderAt_eq_top.2 h), ?_⟩
  rw [← Nat.cast_analyticOrderNatAt htop, ← Nat.cast_analyticOrderNatAt htop'] at h1
  norm_cast at h1
  have := S.N_pos
  omega

end RootSystem

/-- **Teissier's lemma**: for a factor `g` of `F_y` the colength of `(F, g)` exceeds that of
`(F_x, g)` by the order of `g`. -/
theorem finrank_add_of_dvd_partialDeriv (hF0 : constantCoeff F.1 = 0)
    (hreg : ∀ᶠ p in 𝓝[≠] (0 : ℂ × ℂ), germFun F p = 0 → germFun (partialDeriv 1 F) p ≠ 0) :
    ∀ (k : ℕ) (g : convergentSeries), IsYRegular k g → g ∣ partialDeriv 1 F →
      (∀ t, g ∣ t * F → g ∣ t) ∧ (∀ t, g ∣ t * partialDeriv 0 F → g ∣ t) ∧
      Module.Finite ℂ (convergentSeries ⧸ Ideal.span {F, g}) ∧
      Module.Finite ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 F, g}) ∧
      finrank ℂ (convergentSeries ⧸ Ideal.span {F, g}) =
        finrank ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 F, g}) + k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hg hdvd
    have hzero : ∀ z : convergentSeries, ¬IsUnit z → constantCoeff z.1 = 0 := fun z hz => by
      by_contra h
      exact hz (isUnit_of_constantCoeff_ne_zero h)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hu : IsUnit g := isUnit_of_constantCoeff_ne_zero (by
        rw [← coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero (1 : Fin 2)]
        exact hg.2)
      have htop : ∀ h, Ideal.span {h, g} = ⊤ := fun h =>
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hu
      have hs : ∀ h, Subsingleton (convergentSeries ⧸ Ideal.span {h, g}) := fun h => by
        rw [htop]
        exact Submodule.Quotient.subsingleton_iff.2 rfl
      exact ⟨fun t _ => hu.dvd, fun t _ => hu.dvd, inferInstance, inferInstance, by
        rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]⟩
    have hnu : ¬IsUnit g := fun hu => by
      have h := (hu.map (constantCoeff.comp convergentSeries.val.toRingHom)).ne_zero
      refine h ?_
      show constantCoeff g.1 = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      simpa using hg.1 0 hk
    by_cases hirr : Irreducible g
    · obtain ⟨S, hS⟩ := exists_isRootsOf hg hirr.squarefree hk
      obtain ⟨r, hr⟩ := hdvd
      have hy : ∀ i, ∀ᶠ T in 𝓝 0, S.along (partialDeriv 1 F) i T = 0 := fun i => by
        filter_upwards [hS.eq_zero i,
          (S.tendsto_point hS.isCentred i).eventually (eventually_germFun_mul g r)] with T h1 h2
        simp only [RootSystem.along] at h1 ⊢
        rw [hr, h2, Pi.mul_apply, h1, zero_mul]
      have hne : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along F i T ≠ 0 := fun i => by
        filter_upwards [nhdsWithin_le_nhds (hy i),
          nhdsWithin_le_nhds ((S.tendsto_point hS.isCentred i).eventually
            (eventually_nhdsWithin_iff.1 hreg)), self_mem_nhdsWithin] with T h1 h2 h3 h4
        exact h2 (fun h => pow_ne_zero S.N h3 (congrArg Prod.fst h)) h4 h1
      have hpolar := fun i => RootSystem.along_polar hS.isCentred hF0 i (hy i) (hne i)
      obtain ⟨hfin, hrank⟩ := hS.finrank_mul_eq hne
      obtain ⟨hfin', hrank'⟩ := hS.finrank_mul_eq fun i => (hpolar i).1
      rw [Set.pair_comm] at hfin hrank hfin' hrank'
      refine ⟨fun t => hS.dvd_of_dvd_mul hne, fun t => hS.dvd_of_dvd_mul fun i => (hpolar i).1,
        hfin, hfin', Nat.eq_of_mul_eq_mul_left S.N_pos ?_⟩
      rw [hrank, mul_add, hrank', Finset.sum_congr rfl fun i _ => (hpolar i).2,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm k]
    · obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, g = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
        simp only [irreducible_iff, not_and, not_forall, not_or] at hirr
        obtain ⟨a, b, h, h'⟩ := hirr hnu
        exact ⟨a, b, h, h'⟩
      obtain ⟨i, j, rfl, hga, hgb⟩ := hg.exists_of_mul
      have hpos : ∀ {l : ℕ} {c : convergentSeries}, IsYRegular l c → ¬IsUnit c → 0 < l :=
        fun {l c} hl hcu => Nat.pos_of_ne_zero fun h => hl.2 (by
          rw [h, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hzero c hcu])
      have hi := hpos hga ha
      have hj := hpos hgb hb
      obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ :=
        ih i (by omega) a hga ((dvd_mul_right a b).trans hdvd)
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
        ih j (by omega) b hgb ((dvd_mul_left b a).trans hdvd)
      have ha0 : a ≠ 0 := fun h => hga.2 (by simp [h])
      have : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
      have hmul : ∀ {h : convergentSeries}, (∀ t, a ∣ t * h → a ∣ t) →
          (∀ t, b ∣ t * h → b ∣ t) → ∀ t, a * b ∣ t * h → a * b ∣ t := by
        intro h h1 h2 t ht
        obtain ⟨t', rfl⟩ := h1 t ((dvd_mul_right a b).trans ht)
        rw [mul_assoc] at ht
        exact mul_dvd_mul_left a (h2 t' ((mul_dvd_mul_iff_left ha0).1 ht))
      obtain ⟨hf1, hr1⟩ := finrank_quotient_pair_mul (h := F) (b := b) ha0 ha1
      obtain ⟨hf2, hr2⟩ := finrank_quotient_pair_mul (h := partialDeriv 0 F) (b := b) ha0 ha2
      exact ⟨hmul ha1 hb1, hmul ha2 hb2, hf1, hf2, by rw [hr1, hr2, ha5, hb5]; ring⟩

/-- The orders of the differences of the roots through `A i` add up to the order of `F_y` along
that root. -/
theorem RootSystem.IsRootsOf.sum_order_sub {S : RootSystem n} (hS : S.IsRootsOf F) (i : Fin n) :
    analyticOrderNatAt (S.along (partialDeriv 1 F) i) 0 =
      ∑ j ∈ Finset.univ.erase i, analyticOrderNatAt (fun T => S.root i T - S.root j T) 0 := by
  classical
  obtain ⟨W, hW, hdeg, -, u, hu⟩ := exists_weierstrass hS.isYRegular
  set P : ℂ → ℂ := fun T => ∏ j ∈ Finset.univ.erase i, (S.root i T - S.root j T)
  have hd : toSeries (Polynomial.derivative W) =
      F * partialDeriv 1 (u : convergentSeries) + u * partialDeriv 1 F := by
    rw [← partialDeriv_mul, hu, toSeries, partialDeriv_one_aeval,
      show partialDeriv 1 (_root_.PlaneCurve.X 1) = 1 from
        Subtype.ext MvPowerSeries.pderiv_X_self, mul_one]
  have hpt := S.tendsto_point hS.isCentred
  have key : ∀ᶠ T in 𝓝[≠] 0, S.along u i T * S.along (partialDeriv 1 F) i T = P T := by
    filter_upwards [RootSystem.eventually_injective (S := S),
      eventually_all.2 fun j => nhdsWithin_le_nhds (hS.eq_zero j),
      eventually_all.2 fun j => nhdsWithin_le_nhds ((hpt j).eventually
        ((eventually_germFun_toSeries W).and (eventually_germFun_mul F u))),
      nhdsWithin_le_nhds ((hpt i).eventually
        ((eventually_germFun_toSeries (Polynomial.derivative W)).and
          ((eventually_germFun_add (F * partialDeriv 1 (u : convergentSeries))
              (u * partialDeriv 1 F)).and
            ((eventually_germFun_mul F (partialDeriv 1 (u : convergentSeries))).and
              (eventually_germFun_mul (u : convergentSeries) (partialDeriv 1 F))))))]
      with T hinj h0 hWj hder
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hder
    have hroot : ∀ j, (slice W (T ^ S.N)).eval (S.root j T) = 0 := fun j => by
      have e := (hWj j).1
      rw [← hu, (hWj j).2, Pi.mul_apply, show germFun F (S.point j T) = 0 from h0 j, zero_mul] at e
      exact e.symm
    have hprod := slice_eq_prod hW hdeg hinj hroot
    have e : S.along u i T * S.along (partialDeriv 1 F) i T =
        (slice (Polynomial.derivative W) (T ^ S.N)).eval (S.root i T) := by
      rw [hd, hd2, Pi.add_apply, hd3, hd4, Pi.mul_apply, Pi.mul_apply,
        show germFun F (S.point i T) = 0 from h0 i, zero_mul, zero_add] at hd1
      exact hd1
    rw [e, slice_derivative, hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Polynomial.derivative_mul]
    simp [P, Polynomial.eval_prod]
  have hu0 : S.along u i 0 ≠ 0 := by
    rw [RootSystem.along, show S.point i 0 = 0 from
      Prod.ext (zero_pow S.N_pos.ne') (hS.isCentred i), germFun_apply_zero]
    exact (u.isUnit.map (constantCoeff.comp convergentSeries.val.toRingHom)).ne_zero
  have hau := S.analyticAt_along hS.isCentred (u : convergentSeries) i
  have hay := S.analyticAt_along hS.isCentred (partialDeriv 1 F) i
  have hPfun : P = ∏ j ∈ Finset.univ.erase i, fun T => S.root i T - S.root j T := by
    funext T
    simp [P]
  have hfac : ∀ j, AnalyticAt ℂ (fun T => S.root i T - S.root j T) 0 := fun j =>
    (S.analyticAt i).sub (S.analyticAt j)
  have hP : AnalyticAt ℂ P 0 := hPfun ▸ Finset.analyticAt_prod _ fun j _ => hfac j
  have heq : S.along u i * S.along (partialDeriv 1 F) i =ᶠ[𝓝 0] P :=
    ((hau.mul hay).frequently_eq_iff_eventually_eq hP).1 key.frequently
  have hzero : analyticOrderAt (S.along (u : convergentSeries) i) 0 = 0 :=
    hau.analyticOrderAt_eq_zero.2 hu0
  have hord : analyticOrderAt P 0 = analyticOrderAt (S.along (partialDeriv 1 F) i) 0 := by
    rw [← analyticOrderAt_congr heq, analyticOrderAt_mul hau hay, hzero, zero_add]
  rw [analyticOrderNatAt, ← hord, ← analyticOrderNatAt, hPfun]
  refine analyticOrderNatAt_finsetProd _ (fun j _ => hfac j) fun j hj htop => ?_
  obtain ⟨T, h1, h2⟩ := ((S.distinct i j (Finset.ne_of_mem_erase hj).symm).and
    (nhdsWithin_le_nhds (analyticOrderAt_eq_top.1 htop))).exists
  exact h1 (sub_eq_zero.1 h2)

/-- **The orders of the differences of the roots** of a reduced germ regular of order `n` in `y`
add up to `N (μ + n - 1)`. -/
theorem sum_analyticOrderNatAt_sub_eq_of_isYRegular {f : convergentSeries}
    (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f) (hn : IsYRegular n f) (S : RootSystem n)
    (hc : S.IsCentred) (hp : S.Parametrizes (germFun f)) :
    ∑ i, ∑ j ∈ Finset.univ.erase i,
        (analyticOrderNatAt (fun T => S.root i T - S.root j T) 0 : ℤ) =
      S.N * ((milnorNumber f : ℤ) + n - 1) := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hn.2 (by
    rw [h, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hf0])
  have hreg := eventually_partialDeriv_ne_zero hn hf
  have hS : S.IsRootsOf f := .of_parametrizes S hn hc hp
  have hne : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along (partialDeriv 1 f) i T ≠ 0 := fun i => by
    filter_upwards [nhdsWithin_le_nhds (hS.eq_zero i),
      nhdsWithin_le_nhds ((S.tendsto_point hc i).eventually
        (eventually_nhdsWithin_iff.1 hreg)), self_mem_nhdsWithin] with T h1 h2 h3
    exact h2 (fun h => pow_ne_zero S.N h3 (congrArg Prod.fst h)) h1
  obtain ⟨-, -, -, -, hT⟩ := finrank_add_of_dvd_partialDeriv hf0 hreg l _
    (isYRegular_partialDeriv hn) dvd_rfl
  have hrank := (hS.finrank_mul_eq hne).2
  rw [Finset.sum_congr rfl fun i _ => hS.sum_order_sub i, hT] at hrank
  change S.N * (milnorNumber f + l) = _ at hrank
  simp only [← Nat.cast_sum]
  rw [← hrank]
  push_cast
  ring

/-- **The orders of the differences of the roots** in unitary coordinates whose axis is off the
tangent cone add up to `N (μ + n - 1)`. -/
theorem sum_analyticOrderNatAt_sub_eq {f : convergentSeries} (hf0 : constantCoeff f.1 = 0)
    (hf : Squarefree f) {w : ℂ × ℂ} (hn : IsOrder f n) (hform : form f n w ≠ 0)
    (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (S : RootSystem n) (hc : S.IsCentred)
    (hp : S.Parametrizes (germFun f ∘ rotate w)) :
    ∑ i, ∑ j ∈ Finset.univ.erase i,
        (analyticOrderNatAt (fun T => S.root i T - S.root j T) 0 : ℤ) =
      S.N * ((milnorNumber f : ℤ) + n - 1) := by
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_rotate hw
  obtain ⟨hgerm, hform', hord⟩ := hρ f
  have hreg : IsYRegular n (ρ f) := ⟨fun j hj => (hord _ hn).1 _ (by simpa using hj), by
    rw [← form_axis, hform', rotate_axis]
    exact hform⟩
  have hF0 : constantCoeff (ρ f).1 = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero (1 : Fin 2)]
    exact hreg.1 0 (hn.pos hf0)
  have hsq : Squarefree (ρ f) := fun z hz => by
    obtain ⟨z', rfl⟩ := ρ.surjective z
    exact (hf z' ((map_dvd_iff ρ).1 (by rw [map_mul]; exact hz))).map ρ
  rw [sum_analyticOrderNatAt_sub_eq_of_isYRegular hF0 hsq hreg S hc (hp.congr hgerm),
    milnorNumber_eq_of_rotate hw hgerm]

end SkeinStructure.PlaneCurve
