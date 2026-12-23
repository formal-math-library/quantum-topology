/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceGerm
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSplit
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Polar

/-!
# The Milnor number drops at a blow-up

Blowing up a reduced germ of order `m` in coordinates with the axis off the tangent cone divides
its roots by `x`.  The orders of the differences of the roots of the germ add up to `N (μ + m - 1)`
and so do those of each factor of the transform at one residual value, so this factor has a Milnor
number at most `μ - (m - 1) ^ 2`.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.IsRootsOf.squarefree`
* `SkeinStructure.PlaneCurve.milnorNumber_lt_of_factor`
-/

open Filter Polynomial
open scoped Topology
open SkeinStructure.PlaneGerm

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve
open MvPowerSeries (constantCoeff)
open _root_.PlaneCurve (convergentSeries milnorNumber)

/-- The coefficient on the axis `x = 0` of the series of a polynomial. -/
theorem coeff_single_toSeries (P : Polynomial xSeries) (j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) j) (toSeries P).1 =
      ((P.map xExpansion).map PowerSeries.constantCoeff).coeff j := by
  rw [coeff_toSeries, Polynomial.coeff_map, Polynomial.coeff_map,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [xExpansion]

/-- A series with a root system of zeros of its order on the axis is reduced. -/
theorem RootSystem.IsRootsOf.squarefree {m : ℕ} {S : RootSystem m} {q : convergentSeries}
    (hS : S.IsRootsOf q) : Squarefree q := by
  rintro z ⟨t, rfl⟩
  have hdvd : z * z * t ∣ z * t := hS.dvd fun i => by
    filter_upwards [nhdsWithin_le_nhds (hS.eq_zero i), nhdsWithin_le_nhds
      ((S.tendsto_point hS.isCentred i).eventually ((eventually_germFun_mul (z * z) t).and
        ((eventually_germFun_mul z z).and (eventually_germFun_mul z t))))] with T h h'
    simp only [RootSystem.along] at h ⊢
    rw [h'.1, Pi.mul_apply, h'.2.1, Pi.mul_apply] at h
    rw [h'.2.2, Pi.mul_apply]
    rcases mul_eq_zero.1 h with h | h
    · rw [(mul_self_eq_zero.1 h), zero_mul]
    · rw [h, mul_zero]
  have : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  obtain ⟨s, hs⟩ := hdvd
  have hne : z * t ≠ 0 := fun h0 => hS.isYRegular.2 (by
    rw [mul_assoc, h0, mul_zero]; simp)
  refine IsUnit.of_mul_eq_one s (mul_left_cancel₀ hne ?_)
  rw [mul_one]
  calc z * t * (z * s) = z * z * t * s := by ring
    _ = z * t := hs.symm

/-- The orders of the differences of the roots of the twist of a system. -/
theorem RootSystem.analyticOrderNatAt_twist_sub {n : ℕ} (S : RootSystem n) {i j : Fin n}
    (hij : i ≠ j) :
    analyticOrderNatAt (fun T => S.twist.root i T - S.twist.root j T) 0 =
      S.N + analyticOrderNatAt (fun T => S.root i T - S.root j T) 0 := by
  have han : AnalyticAt ℂ (fun T => S.root i T - S.root j T) 0 :=
    (S.analyticAt i).sub (S.analyticAt j)
  have hne : analyticOrderAt (fun T => S.root i T - S.root j T) 0 ≠ ⊤ := fun htop => by
    obtain ⟨T, h1, h2⟩ := ((S.distinct i j hij).and
      (nhdsWithin_le_nhds (analyticOrderAt_eq_top.1 htop))).exists
    exact h1 (sub_eq_zero.1 h2)
  have hpow : AnalyticAt ℂ (fun T : ℂ => T ^ S.N) 0 := analyticAt_id.pow _
  have hord : analyticOrderAt (fun T : ℂ => T ^ S.N) 0 = (S.N : ℕ∞) :=
    hpow.analyticOrderAt_eq_natCast.2 ⟨fun _ => 1, analyticAt_const, one_ne_zero,
      Filter.Eventually.of_forall fun T => by simp⟩
  have e : (fun T => S.twist.root i T - S.twist.root j T) =
      (fun T : ℂ => T ^ S.N) * fun T => S.root i T - S.root j T := by
    funext T
    simp [RootSystem.twist_root, mul_sub]
  rw [e, analyticOrderNatAt, analyticOrderAt_mul hpow han, hord,
    ← Nat.cast_analyticOrderNatAt hne]
  rfl

/-- **The Milnor number drops at a point of a blow-up.** A factor at one residual value of the
transform of a singular reduced germ has a smaller Milnor number than the germ. -/
theorem milnorNumber_lt_of_factor {f : convergentSeries} (hsq : Squarefree f) {m : ℕ} (hm : 2 ≤ m)
    (hord : IsOrder f m) (hform : form f m (0, 1) ≠ 0) {W₀ P Q : Polynomial xSeries}
    (hW : W₀ = P * Q) (hP : P.Monic) (hQ : Q.Monic) (hdeg : W₀.natDegree = m)
    (hf : Associated f (toSeries (W₀.scaleRoots xVar))) (hPpos : 0 < P.natDegree) (c : ℂ)
    (hres : P.map (PowerSeries.constantCoeff.comp xExpansion) =
      (Polynomial.X - Polynomial.C c) ^ P.natDegree)
    (hco : IsCoprime (P.map (PowerSeries.constantCoeff.comp xExpansion))
      (Q.map (PowerSeries.constantCoeff.comp xExpansion))) :
    milnorNumber (toSeries (P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c)))) <
      milnorNumber f := by
  classical
  subst hW
  have hW₀ : (P * Q).Monic := hP.mul hQ
  have hf0 : constantCoeff f.1 = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hord.1 0 (by simp; omega)
  -- roots of the germ over the axis
  have hw : ‖((0 : ℂ), (1 : ℂ)).1‖ ^ 2 + ‖((0 : ℂ), (1 : ℂ)).2‖ ^ 2 = 1 := by simp
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_rotate hw
  obtain ⟨hgerm, hform', hord'⟩ := hρ f
  have hord'' := hord' m hord
  have hform'' : form (ρ f) m (0, 1) ≠ 0 := by
    rw [hform', rotate_axis]
    exact hform
  have hf0' : constantCoeff (ρ f).1 = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hord''.1 0 (by simp; omega)
  have hsq' : Squarefree (ρ f) := fun z hz => by
    obtain ⟨z', rfl⟩ := ρ.surjective z
    exact (hsq z' ((map_dvd_iff ρ).1 (by rw [map_mul]; exact hz))).map ρ
  obtain ⟨S, hc, hp, -⟩ := exists_rootSystem_of_form_ne_zero hf0' hsq' hord'' hw hform''
  have hpf : S.Parametrizes (germFun f) := by
    refine hp.congr ?_
    have ht : Tendsto (rotate ((0 : ℂ), (1 : ℂ))) (𝓝 0) (𝓝 0) :=
      (rotate _).continuous.tendsto' 0 0 (map_zero _)
    filter_upwards [ht.eventually hgerm] with p hp'
    rw [Function.comp_apply, hp', Function.comp_apply]
    congr 1
    simp [rotate_apply]
  have hsum := sum_analyticOrderNatAt_sub_eq hf0' hsq' hord'' hform'' hw S hc hp
  rw [milnorNumber_eq_of_rotate hw hgerm] at hsum
  -- roots of the transform, split at the residual values
  have hS : S.IsSliceRoots ((P * Q).scaleRoots xVar) := isSliceRoots_of_parametrizes
    (Polynomial.monic_scaleRoots_iff _ |>.2 hW₀)
    (by rw [Polynomial.natDegree_scaleRoots, hdeg]) hf S hc hpf
  obtain ⟨S₀, hN₀, hS₀, hr₀⟩ := exists_strictSystem S hS hW₀
  obtain ⟨hn, S₁, S₂, hN, hne, e, hS₁, -, hN₁, hr⟩ := hS₀.exists_append hP hQ hco
  set Sc := S₁.translate (fun _ => -c) analyticAt_const (Filter.Eventually.of_forall fun _ => rfl)
  have hSc : Sc.IsSliceRoots
      (P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))) := by
    have h := hS₁.translate (-c)
    rwa [map_neg, map_neg, sub_neg_eq_add] at h
  set Pc := P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))
  have hres' : (Pc.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ P.natDegree := by
    rw [Polynomial.map_map, Polynomial.map_comp, hres, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    have : (PowerSeries.constantCoeff.comp xExpansion) (algebraMap ℂ xSeries c) = c := by
      rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [xExpansion, MvPowerSeries.algebraMap_apply]
    simp [this]
  obtain ⟨hcc, hpc⟩ := hSc.parametrizes hPpos hres'
  have hy : IsYRegular P.natDegree (toSeries Pc) := by
    refine ⟨fun j hj => ?_, ?_⟩ <;> rw [coeff_single_toSeries, hres', Polynomial.coeff_X_pow]
    · exact if_neg hj.ne
    · simp
  have h0c : constantCoeff (toSeries Pc).1 = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← Finsupp.single_zero (1 : Fin 2)]
    exact hy.1 0 hPpos
  have hsum' := sum_analyticOrderNatAt_sub_eq_of_isYRegular h0c
    (RootSystem.IsRootsOf.of_parametrizes Sc hy hcc hpc).squarefree hy Sc hcc hpc
  -- compare the orders
  set d : Fin P.natDegree → Fin P.natDegree → ℤ := fun a b =>
    (analyticOrderNatAt (fun T => Sc.root a T - Sc.root b T) 0 : ℤ) with hd
  set D : Fin m → Fin m → ℤ := fun i j =>
    (analyticOrderNatAt (fun T => S.root i T - S.root j T) 0 : ℤ) with hD
  have hDeq : ∀ i j, i ≠ j → D i j =
      S₀.N + (analyticOrderNatAt (fun T => S₀.root i T - S₀.root j T) 0 : ℤ) := by
    intro i j hij
    have : (fun T => S.root i T - S.root j T) =ᶠ[𝓝 0]
        fun T => S₀.twist.root i T - S₀.twist.root j T := (hr₀ i).sub (hr₀ j)
    rw [hD]
    simp only [analyticOrderNatAt, analyticOrderAt_congr this]
    rw [← analyticOrderNatAt, RootSystem.analyticOrderNatAt_twist_sub S₀ hij]
    push_cast
    rfl
  let emb : Fin P.natDegree ↪ Fin m := ((Fin.castAddEmb Q.natDegree).trans
    (finCongr hn).toEmbedding).trans e.toEmbedding
  have hemb : ∀ a, S₀.root (emb a) =ᶠ[𝓝 0] S₁.root a := fun a => by
    have h := hr (finCongr hn (Fin.castAdd Q.natDegree a))
    simpa [emb, RootSystem.append] using h
  have hdD : ∀ a b, a ≠ b → D (emb a) (emb b) = (S₀.N : ℤ) + d a b := by
    intro a b hab
    have heq : (fun T => S₀.root (emb a) T - S₀.root (emb b) T) =ᶠ[𝓝 0]
        fun T => Sc.root a T - Sc.root b T := by
      filter_upwards [hemb a, hemb b] with T h h'
      simp [Sc, RootSystem.translate, h, h']
    rw [hDeq _ _ (emb.injective.ne hab), hd]
    simp only [analyticOrderNatAt, analyticOrderAt_congr heq]
  have hNm : (Sc.N : ℤ) = S.N := by
    show (S₁.N : ℤ) = S.N
    rw [hN₁, hN₀]
  have hlow : ∀ i j, i ≠ j → (S₀.N : ℤ) ≤ D i j := fun i j hij => by
    rw [hDeq i j hij]
    simp
  have hineq : (∑ i, ∑ j ∈ Finset.univ.erase i, (D i j - (S₀.N : ℤ))) ≥
      ∑ a, ∑ b ∈ Finset.univ.erase a, d a b := by
    calc ∑ a, ∑ b ∈ Finset.univ.erase a, d a b
        = ∑ a, ∑ b ∈ Finset.univ.erase a, (D (emb a) (emb b) - (S₀.N : ℤ)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => by
            rw [hdD a b (Finset.ne_of_mem_erase hb).symm]; ring
      _ = ∑ i ∈ Finset.univ.map emb, ∑ j ∈ (Finset.univ.map emb).erase i,
            (D i j - (S₀.N : ℤ)) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.map_erase, Finset.sum_map]
      _ ≤ ∑ i ∈ Finset.univ.map emb, ∑ j ∈ Finset.univ.erase i, (D i j - (S₀.N : ℤ)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase _ (Finset.subset_univ _))
            fun j hj _ => sub_nonneg.2 (hlow i j (Finset.ne_of_mem_erase hj).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => Finset.sum_nonneg fun j hj =>
              sub_nonneg.2 (hlow i j (Finset.ne_of_mem_erase hj).symm)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd, hD, hsum, hsum'] at hineq
  rw [hNm, hN₀] at hineq
  have hk : (P.natDegree : ℤ) ≥ 1 := by exact_mod_cast hPpos
  have hm' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hm'] at hineq
  have hN' : (0 : ℤ) < S.N := by exact_mod_cast S.N_pos
  have h2 : (milnorNumber (toSeries Pc) : ℤ) + P.natDegree - 1 ≤
      (milnorNumber f : ℤ) + m - 1 - m * (m - 1) := by
    refine le_of_mul_le_mul_left ?_ hN'
    linarith [hineq]
  have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have : (milnorNumber (toSeries Pc) : ℤ) < milnorNumber f := by nlinarith
  exact_mod_cast this

end SkeinStructure.PlaneCurve

end
