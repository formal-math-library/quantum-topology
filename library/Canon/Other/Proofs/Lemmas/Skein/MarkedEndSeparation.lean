import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Separating the ends of a link

A diagram has no crossing near its ends: two strands there would have proportional velocities,
and a strand is injective near its end. So the heights of a link can be changed near the ends
alone, and every link has the crossing data of one with all ends at different heights.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A regular path is injective near each parameter. -/
lemma IsRegularPath.eventually_injOn {c : ℝ → S.carrier} (hc : IsRegularPath S c) {e : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 e, InjOn c (U ∩ Icc 0 1) := by
  set G := extChartAt (𝓡∂ 2) (c e) ∘ c with hG
  have hsrc : c e ∈ (chartAt (EuclideanHalfSpace 2) (c e)).source := mem_chart_source _ _
  have hd := hc.hasDerivWithinAt_extChartAt he hsrc
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) e := uniqueDiffOn_Icc_zero_one e he
  have hne : derivWithin G (Icc 0 1) e ≠ 0 := by
    rw [hd.derivWithin hu]
    exact fun h => hc.velocity_ne_zero e he
      ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source (c e))).injective
        (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, derivWithin G (Icc 0 1) e k ≠ 0 :=
    not_forall.1 fun h => hne (by ext i; simpa using h i)
  have h1 : ∀ᶠ y in 𝓝[Icc 0 1] e, derivWithin G (Icc 0 1) y k ≠ 0 :=
    ((PiLp.continuous_apply 2 _ k).continuousAt.comp_continuousWithinAt
      (hc.continuousWithinAt_derivWithin he hsrc)).eventually_ne hk
  have h2 : ∀ᶠ y in 𝓝[Icc 0 1] e, c y ∈ (chartAt (EuclideanHalfSpace 2) (c e)).source :=
    (hc.continuousOn e he).eventually ((chartAt _ _).open_source.mem_nhds hsrc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  refine ⟨Metric.ball e ε, Metric.ball_mem_nhds e hε, fun x hx y hy hxy => ?_⟩
  by_contra hne'
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm (Ne.symm hne') ((not_lt.1 hlt).lt_of_ne (Ne.symm hne'))
  have hsub : Icc x y ⊆ Metric.ball e ε ∩ Icc 0 1 :=
    (((convex_ball e ε).inter (convex_Icc 0 1)).ordConnected).out hx hy
  have hD : ∀ z ∈ Icc x y, HasDerivWithinAt (fun t => G t k)
      (derivWithin G (Icc 0 1) z k) (Icc 0 1) z := fun z hz => by
    have h := hc.hasDerivWithinAt_extChartAt (hsub hz).2 (hball (hsub hz)).2
    rw [h.derivWithin (uniqueDiffOn_Icc_zero_one z (hsub hz).2)]
    exact (PiLp.hasFDerivAt_apply 2 (G z) k).comp_hasDerivWithinAt z h
  obtain ⟨z, hz, h0⟩ := exists_hasDerivAt_eq_zero hlt
    (fun t ht => (hD t ht).continuousWithinAt.mono fun s hs => (hsub hs).2)
    (by simp only [hG, Function.comp_apply, hxy])
    fun t ht => (hD t (Ioo_subset_Icc_self ht)).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs => (hsub hs).2)
  exact (hball (hsub (Ioo_subset_Icc_self hz))).1 h0

namespace CurveDiagram

/-- Near an end an arc meets no strand, itself included. -/
lemma eventually_eq_of_curve_eq (D : CurveDiagram S) {i : Fin D.numCurves}
    (hi : D.isArc i = true) (b : Bool) :
    ∀ᶠ s in 𝓝[Icc 0 1 \ {endParam b}] endParam b, ∀ j, ∀ t ∈ paramDomain (D.isArc j),
      D.curve i s = D.curve j t → j = i ∧ t = s := by
  by_contra hcon
  obtain ⟨σ, hσ, hσe⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually eventually_mem_nhdsWithin)
  have hP : ∀ n, ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, D.curve i (σ n) = D.curve j t ∧ ¬(j = i ∧ t = σ n) := by
    intro n
    obtain ⟨hn, -⟩ := hσe n
    push Not at hn
    obtain ⟨j, t, ht, hjt, hne⟩ := hn
    rcases hj : D.isArc j with _ | _
    · obtain ⟨y, hy, hyt⟩ := ((D.isTransverse.periodic hj).image_Icc one_pos 0).symm ▸
        (mem_range_self t : D.curve j t ∈ range (D.curve j))
      rw [zero_add] at hy
      exact ⟨j, y, hy, hjt.trans hyt.symm,
        fun h => Bool.false_ne_true (hj.symm.trans ((congrArg D.isArc h.1).trans hi))⟩
    · rw [hj] at ht
      exact ⟨j, t, ht, hjt, fun h => hne h.1 h.2⟩
  obtain ⟨j, t, ht, φ, hφ, τ, hτ, hτt, hp⟩ := exists_subseq_witness hP
  have hlim := (tendsto_nhdsWithin_iff.1 hσ).1.comp hφ.tendsto_atTop
  obtain ⟨hx, ρ, hρ, hv, hq, -⟩ := (D.isRegularPath i).exists_smul_velocity (D.isRegularPath j)
    (fun n => (hσe (φ n)).2.1) hτ (fun n => (hσe (φ n)).2.2) hlim hτt fun n => (hp n).1
  obtain ⟨hj, a, rfl⟩ := (D.isTransverse.mem_marked_iff (D.Icc_subset_paramDomain j ht)).1
    (hx ▸ D.isTransverse.end_mem_marked hi b)
  let A : D.ends := ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let B : D.ends := ⟨(j, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hr : 0 < signOf (!b) * ρ * signOf (!a) :=
    (signOf_mul_nonneg (fun n => (hσe (φ n)).2.1) hτ hq).lt_of_ne (Ne.symm (mul_ne_zero
      (mul_ne_zero (signOf_ne_zero _) hρ) (signOf_ne_zero _)))
  have e : ∀ (c : ℝ → S.carrier) (d : Bool),
      endVelocity S c d = signOf (!d) • curveVelocityWithin S true c (endParam d) := by
    intro c d; cases d <;> rfl
  have hAB : A = B := D.eq_of_endVec (a := A) (b := B) hx hr (by
    simp only [endVec, A, B, e, hv, smul_smul, mul_assoc, signOf_mul_self, mul_one])
  obtain ⟨rfl, rfl⟩ : i = j ∧ b = a :=
    ⟨congrArg (fun c : D.ends => c.1.1) hAB, congrArg (fun c : D.ends => c.1.2) hAB⟩
  obtain ⟨U, hU, hinj⟩ := (D.isRegularPath i).eventually_injOn (endParam_mem_paramDomain b)
  obtain ⟨n, hn₁, hn₂⟩ := ((hlim.eventually_mem hU).and (hτt.eventually_mem hU)).exists
  exact (hp n).2 ⟨rfl, hinj ⟨hn₂, hτ n⟩ ⟨hn₁, (hσe (φ n)).2.1⟩ (hp n).1.symm⟩

end CurveDiagram

open Classical in
/-- When all marked points are on the boundary, a link has the crossing data of a link with no two
ends at the same height. -/
theorem Link.exists_sameCrossings_injective (hS : S.BoundaryMarked) (L : Link S) :
    ∃ L' : Link S, L.SameCrossings L' ∧
      ∀ a ∈ L'.ends, ∀ b ∈ L'.ends,
        L'.height a.1 (endParam a.2) = L'.height b.1 (endParam b.2) → a = b := by
  obtain ⟨δ, hδ, hfree⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, L.isArc i = true → ∀ b, ∀ s ∈ Icc (0 : ℝ) 1,
      s ≠ endParam b → |s - endParam b| < δ → ∀ j, ∀ t ∈ paramDomain (L.isArc j),
        L.curve i s = L.curve j t → j = i ∧ t = s := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : Fin L.numCurves × Bool, L.isArc p.1 = true →
        ∀ s ∈ Icc (0 : ℝ) 1, s ≠ endParam p.2 → |s - endParam p.2| < δ →
          ∀ j, ∀ t ∈ paramDomain (L.isArc j), L.curve p.1 s = L.curve j t → j = p.1 ∧ t = s := by
      refine eventually_all.2 fun p => ?_
      by_cases hp : L.isArc p.1 = true
      · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1
          (L.toCurveDiagram.eventually_eq_of_curve_eq hp p.2)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hε)] with δ hδ _ s hs hne hlt
        exact hb ⟨hlt.trans hδ, hs, hne⟩
      · exact .of_forall fun δ h => absurd h hp
    obtain ⟨δ, hδ, h0, h1⟩ := (h.and ((eventually_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (eventually_le_nhds one_pos)))).exists
    exact ⟨δ, h0, h1, fun i hi b => hδ (i, b) hi⟩
  obtain ⟨hδ1, hfree⟩ := hfree
  let N : Fin L.numCurves → Bool → ℝ := fun i b => ((2 * i.val + b.toNat : ℕ) : ℝ)
  let bump : Bool → ℝ → ℝ := fun b t => max 0 (1 - |t - endParam b| / δ)
  let g : Fin L.numCurves → ℝ → ℝ := fun i t => if L.isArc i = true then
    ∑ b : Bool, (N i b - L.height i (endParam b)) * bump b t else 0
  have hzero : ∀ i, ∀ s ∈ innerDomain (L.isArc i), ∀ j, ∀ t ∈ innerDomain (L.isArc j),
      L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) → g i s = 0 := by
    intro i s hs j t ht he hne
    by_cases hi : L.isArc i = true
    · simp only [g, if_pos hi]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (max_eq_left ?_)
      rw [sub_nonpos, one_le_div hδ]
      by_contra hlt
      rw [hi] at hs
      obtain ⟨rfl, rfl⟩ := hfree i hi b s (Ioo_subset_Icc_self hs) (by
        rintro rfl; cases b <;> simp [innerDomain, endParam] at hs) (not_le.1 hlt) j t
        (innerDomain_subset _ ht) he
      exact hne ⟨rfl, 0, by simp⟩
    · simp [g, hi]
  let L' : Link S :=
    { toCurveDiagram := L.toCurveDiagram
      height := fun i t => L.height i t + g i t
      continuous_height := fun i => by
        refine (L.continuous_height i).add ?_
        by_cases hi : L.isArc i = true
        · simp only [g, bump, if_pos hi, Fintype.sum_bool]; fun_prop
        · simp only [g, if_neg hi]; fun_prop
      periodic_height := fun i hi t => by simp [g, hi, L.periodic_height i hi t]
      height_ne := fun i j s hs t ht he hne => by
        rw [hzero i s hs j t ht he hne, hzero j t ht i s hs he.symm fun ⟨hji, k, hk⟩ =>
          hne ⟨hji.symm, -k, by push_cast; linarith⟩, add_zero, add_zero]
        exact L.height_ne i j s hs t ht he hne }
  refine ⟨L', ⟨rfl, fun x hx' => ?_⟩, fun a ha b hb h => ?_⟩
  · have hx : x ∉ S.marked := hx'.elim id fun h hm => h (hS hm)
    funext u w
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩
    all_goals
      refine ⟨i, s, hs, j, t, ht, hi, hj, ?_, hu, hw⟩
      have hin : ∀ k r, r ∈ paramDomain (L.isArc k) → L.curve k r = x →
          r ∈ innerDomain (L.isArc k) := fun k r hr hk =>
        (mem_innerDomain_or_eq_endParam hr).resolve_right fun ⟨hk', c, hc⟩ =>
          hx (hk ▸ hc ▸ L.isTransverse.end_mem_marked hk' c)
      by_cases hne : i = j ∧ ∃ k : ℤ, t = s + k
      · obtain ⟨rfl, k, rfl⟩ := hne
        rcases hai : L.isArc i with _ | _
        · exact absurd hlt (by
            simp [L', g, hai, show L.height i (s + k) = L.height i s by
              simpa using (L.periodic_height i hai).int_mul k s])
        · have hs' := hin i s hs hi
          have ht' := hin i _ ht hj
          rw [hai] at hs' ht'
          obtain rfl : k = 0 := by
            have h1 : (k : ℝ) < 1 := by linarith [ht'.2, hs'.1]
            have h2 : (-1 : ℝ) < k := by linarith [ht'.1, hs'.2]
            have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            omega
          simp at hlt
      · have heq := hi.trans hj.symm
        have hs' := hin i s hs hi
        have ht' := hin j t ht hj
        have hne₂ : ¬(j = i ∧ ∃ k : ℤ, s = t + k) := by
          rintro ⟨hji, k, hk⟩
          exact hne ⟨hji.symm, -k, by push_cast; linarith⟩
        have e₁ : g i s = 0 := hzero i s hs' j t ht' heq hne
        have e₂ : g j t = 0 := hzero j t ht' i s hs' heq.symm hne₂
        simpa [L', e₁, e₂] using hlt
  · have key : ∀ c ∈ L.ends, L'.height c.1 (endParam c.2) = N c.1 c.2 := by
      rintro ⟨i, c⟩ hc
      have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).2 hδ1
      have hm : max 0 (1 - δ⁻¹) = 0 := max_eq_left (by rw [one_div] at h1; linarith)
      cases c <;> simp [L', g, bump, (Finset.mem_filter.1 hc).2, endParam, hm]
    rw [key a ha, key b hb] at h
    obtain ⟨i, c⟩ := a; obtain ⟨j, d⟩ := b
    have h' : 2 * i.val + c.toNat = 2 * j.val + d.toNat := by exact_mod_cast
      (show ((2 * i.val + c.toNat : ℕ) : ℝ) =
        ((2 * j.val + d.toNat : ℕ) : ℝ) from h)
    have := c.toNat_le; have := d.toNat_le
    have hij : i = j := Fin.ext (by omega)
    have hcd : c.toNat = d.toNat := by omega
    cases c <;> cases d <;> simp_all

end Canon.MarkedSurface

end
