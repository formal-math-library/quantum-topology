import Canon.TangleGeneral.Continuous.Proofs.Smoothing.Approximation

/-!
# Approximations converging to a map smooth along fibres

A map smooth along fibres, smooth relative to a closed set of parameters, is the value at zero of
a family over one more real parameter which is smooth along fibres, jointly smooth where that
parameter is positive, fixed over the closed set, and within prescribed bounds of the map on
compact sets covering its domain.  So whatever holds on an open set of parameters of a continuous
family holds at a jointly smooth approximation.

## Main results

* `TangleGeneral.Continuous.exists_smoothInterpolation`: the family.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

namespace TangleGeneral.Continuous

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {g : E × V → F} {W : Set (E × V)}

open Classical in
/-- **Approximations in a family.** A map smooth along fibres extends to a family over a real
parameter, the map itself up to `0`, which is jointly smooth at positive values of the parameter
and close to the map in prescribed finite orders on compact sets whose interiors cover. -/
theorem exists_smoothInterpolation (hW : IsOpen W) (hg : IsSmoothAlongFibres g W) {H : Set V}
    (hH : IsClosed H) (hgH : IsRelSmooth g W H) {K : ℕ → Set (E × V)} (hK : ∀ ν, IsCompact (K ν))
    (hKW : ∀ ν, K ν ⊆ W) (hcov : ∀ q ∈ W, ∃ ν, K ν ∈ 𝓝 q)
    (hfin : ∀ L ⊆ W, IsCompact L → {ν | (K ν ∩ L).Nonempty}.Finite) (m : ℕ → ℕ) {ε : ℕ → ℝ}
    (hε : ∀ ν, 0 < ε ν) :
    ∃ G : E × (V × ℝ) → F,
      IsSmoothAlongFibres G {q | (q.1, q.2.1) ∈ W} ∧
      ContDiffOn ℝ ∞ G {q | (q.1, q.2.1) ∈ W ∧ 0 < q.2.2} ∧
      (∀ e v (s : ℝ), s ≤ 0 → G (e, (v, s)) = g (e, v)) ∧
      (∀ e v (s : ℝ), (e, v) ∈ W → v ∈ H → G (e, (v, s)) = g (e, v)) ∧
      ∀ (s : ℝ) ν, ∀ q ∈ K ν, ∀ i ≤ m ν,
        ‖fibreIterate i G (q.1, (q.2, s)) - fibreIterate i g q‖ ≤ ε ν := by
  choose A hA hAH hAclose using fun N : ℕ ↦ exists_smoothApproximation_order hW hg hH hgH hK hKW
    hfin (fun ν ↦ max (m ν) N) (ε := fun ν ↦ min (ε ν) (1 / ((N : ℝ) + 1)))
    fun ν ↦ lt_min (hε ν) Nat.one_div_pos_of_nat
  let U : ℕ → Set ℝ := fun N ↦ {s | 1 / ((N : ℝ) + 2) < s ∧ (N : ℝ) * s < 1}
  have hU : ∀ N, IsOpen (U N) := fun N ↦
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  obtain ⟨ψ, hψ⟩ := exists_smoothPartition (isOpen_Ioi (a := (0 : ℝ))) U hU fun s hs ↦ by
    have hs : (0 : ℝ) < s := hs
    refine mem_iUnion.2 ⟨⌈1 / s⌉₊ - 1, ?_, ?_⟩
    · rw [one_div_lt (by positivity) hs]
      have h₁ : 1 / s ≤ (⌈1 / s⌉₊ : ℝ) := Nat.le_ceil _
      have h₂ : ((⌈1 / s⌉₊ : ℝ)) ≤ ((⌈1 / s⌉₊ - 1 : ℕ) : ℝ) + 1 := by norm_cast; omega
      linarith
    · have h₁ : (⌈1 / s⌉₊ : ℝ) < 1 / s + 1 := Nat.ceil_lt_add_one (by positivity)
      have h₂ : 0 < ⌈1 / s⌉₊ := Nat.ceil_pos.2 (by positivity)
      rw [Nat.cast_sub h₂, Nat.cast_one, ← lt_div_iff₀ hs]
      linarith
  let D : Set (E × (V × ℝ)) := {q | (q.1, q.2.1) ∈ W}
  have hπ : Continuous fun q : E × (V × ℝ) ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hD : IsOpen D := hW.preimage hπ
  let P : Set (E × (V × ℝ)) := {q | q ∈ D ∧ 0 < q.2.2}
  have hP : IsOpen P := hD.inter (isOpen_lt continuous_const continuous_snd.snd)
  have hρ : IsSmoothPartition P (fun N ↦ {q | q ∈ P ∧ q.2.2 ∈ U N}) fun N q ↦ ψ N q.2.2 := by
    refine ⟨fun N ↦ (hψ.contDiffOn N).comp contDiff_snd.snd.contDiffOn fun q hq ↦ hq.2,
      fun N q ↦ hψ.nonneg N _, fun q hq ↦ ?_⟩
    obtain ⟨t, O, hO, hqO, hOM, hOU, hy⟩ := hψ.exists_finset q.2.2 hq.2
    exact ⟨t, P ∩ {y | y.2.2 ∈ O}, hP.inter (hO.preimage continuous_snd.snd), ⟨hq, hqO⟩,
      inter_subset_left, fun N hN y hy' ↦ ⟨hy'.1, hOU N hN hy'.2⟩, fun y hy' ↦ hy _ hy'.2⟩
  have hAP : ∀ N, ContDiffOn ℝ ∞ (fun q : E × (V × ℝ) ↦ A N (q.1, q.2.1)) P := fun N ↦
    (hA N).comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun q hq ↦ hq.1
  let S : E × (V × ℝ) → F := fun q ↦ ∑ᶠ N, ψ N q.2.2 • A N (q.1, q.2.1)
  let G : E × (V × ℝ) → F := fun q ↦ if q.2.2 ≤ 0 then g (q.1, q.2.1) else S q
  have hGS : EqOn G S P := fun q hq ↦ if_neg hq.2.not_ge
  have hG0 : ∀ e v (s : ℝ), s ≤ 0 → G (e, (v, s)) = g (e, v) := fun e v s hs ↦ if_pos hs
  have hGP : ContDiffOn ℝ ∞ G P := by
    refine ContDiffOn.congr ?_ hGS
    have h := hρ.contDiffOn_glue (g := fun N q ↦ A N (q.1, q.2.1)) isOpen_univ
      (fun N ↦ hP.inter ((hU N).preimage continuous_snd.snd))
      fun N ↦ (hAP N).mono fun q hq ↦ hq.1.1
    rwa [inter_univ] at h
  have hsm : IsSmoothAlongFibres G P := isSmoothAlongFibres_of_contDiffOn hP hGP
  have hbound : ∀ q ∈ P, ∀ i (δ : ℝ), (∀ N, q.2.2 ∈ U N →
      ‖fibreIterate i (A N) (q.1, q.2.1) - fibreIterate i g (q.1, q.2.1)‖ ≤ δ) →
        ‖fibreIterate i G q - fibreIterate i g (q.1, q.2.1)‖ ≤ δ := by
    intro q hq i δ hδ
    obtain ⟨t, O, hO, hqO, hOP, hOU, hsum, heq⟩ :=
      hρ.exists_eqOn_sum (fun N y ↦ A N (y.1, y.2.1)) hq
    have hsA : ∀ N ∈ t, IsSmoothAlongFibres (fun y : E × (V × ℝ) ↦ A N (y.1, y.2.1)) O :=
      fun N _ ↦ isSmoothAlongFibres_of_contDiffOn hO ((hAP N).mono hOP)
    rw [fibreIterate_congr hO (fun y hy ↦ (hGS (hOP hy)).trans (heq hy)) hqO,
      fibreIterate_sum t (fun N hN ↦ isSmoothAlongFibres_smul hO
        (isSmoothAlongFibres_of_contDiffOn hO ((hρ.contDiffOn N).mono hOP)) (hsA N hN)) hqO,
      Finset.sum_congr rfl fun N hN ↦ fibreIterate_param_smul
        (c := fun p : V × ℝ ↦ ψ N p.2) (hsA N hN) hqO i, ← dist_eq_norm]
    exact Metric.mem_closedBall.1 ((convex_closedBall (fibreIterate i g (q.1, q.2.1)) δ).sum_mem
      (fun N _ ↦ hψ.nonneg N _) (hsum q hqO) fun N hN ↦ Metric.mem_closedBall.2
        ((dist_eq_norm _ _).trans_le (hδ N (hOU N hN hqO).2)))
  have hzero : ∀ q : E × (V × ℝ), q.2.2 ≤ 0 → ∀ i,
      fibreIterate i G q = fibreIterate i g (q.1, q.2.1) := fun q hq i ↦
    congrArg (fun f ↦ iteratedFDeriv ℝ i f q.1) (funext fun e ↦ hG0 e _ _ hq)
  refine ⟨G, ⟨fun q hq ↦ ?_, fun i q hq ↦ ?_⟩, hGP, hG0, fun e v s he hv ↦ ?_,
    fun s ν q hq i hi ↦ ?_⟩
  · rcases le_or_gt q.2.2 0 with h | h
    · rw [show (fun e ↦ G (e, q.2)) = fun e ↦ g (e, q.2.1) from funext fun e ↦ hG0 e _ _ h]
      exact hg.1 _ hq
    · exact hsm.1 q ⟨hq, h⟩
  · rcases le_or_gt q.2.2 0 with h | h
    swap
    · exact ((hsm.2 i).continuousAt (hP.mem_nhds ⟨hq, h⟩)).continuousWithinAt
    change Tendsto (fibreIterate i G) (𝓝[D] q) (𝓝 (fibreIterate i G q))
    rw [hzero q h]
    have hf : Tendsto (fun y : E × (V × ℝ) ↦ fibreIterate i g (y.1, y.2.1)) (𝓝[D] q)
        (𝓝 (fibreIterate i g (q.1, q.2.1))) :=
      ((hg.2 i).continuousWithinAt hq).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hπ.continuousWithinAt, eventually_mem_nhdsWithin⟩)
    obtain ⟨ν, hν⟩ := hcov _ hq
    have hev : ∀ᶠ y in 𝓝[D] q, ‖fibreIterate i G y - fibreIterate i g (y.1, y.2.1)‖ ≤
        2 * max y.2.2 0 := by
      have hs : ∀ᶠ y in 𝓝[D] q, y.2.2 < 1 / ((i : ℝ) + 2) :=
        (continuous_snd.snd.continuousWithinAt.eventually_lt continuousWithinAt_const
          (h.trans_lt (by positivity)))
      filter_upwards [self_mem_nhdsWithin, hs,
        hπ.continuousWithinAt.eventually (eventually_mem_set.2 hν)] with y hyD hys hyK
      rcases le_or_gt y.2.2 0 with hy | hy
      · rw [hzero y hy, sub_self, norm_zero]
        positivity
      refine hbound y ⟨hyD, hy⟩ i _ fun N ⟨hN₁, _⟩ ↦ ?_
      have hiN : i ≤ N := by
        have := (one_div_lt_one_div (by positivity) (by positivity)).1 (hN₁.trans hys)
        exact_mod_cast (by linarith : (i : ℝ) ≤ N)
      refine (hAclose N ν _ hyK i (hiN.trans (le_max_right _ _))).trans
        ((min_le_right _ _).trans ?_)
      rw [max_eq_left hy.le]
      calc 1 / ((N : ℝ) + 1) ≤ 2 * (1 / ((N : ℝ) + 2)) := by
            field_simp
            linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        _ ≤ 2 * y.2.2 := by linarith
    have hlim : Tendsto (fun y : E × (V × ℝ) ↦ 2 * max y.2.2 0) (𝓝[D] q) (𝓝 0) := by
      have hc : Continuous fun y : E × (V × ℝ) ↦ 2 * max y.2.2 0 := by fun_prop
      have := (hc.tendsto q).mono_left (nhdsWithin_le_nhds (s := D))
      rwa [max_eq_right h, mul_zero] at this
    have hsum := (squeeze_zero_norm' hev hlim).add hf
    simp only [sub_add_cancel, zero_add] at hsum
    exact hsum
  · rcases le_or_gt s 0 with h | h
    · exact hG0 e v s h
    rw [hGS (x := (e, (v, s))) ⟨he, h⟩]
    exact hρ.glue_mem_convex (fun N y ↦ A N (y.1, y.2.1)) (x := (e, (v, s))) ⟨he, h⟩
      (convex_singleton (g (e, v))) fun N _ ↦ hAH N ⟨he, hv⟩
  · rcases le_or_gt s 0 with h | h
    · rw [hzero (q.1, (q.2, s)) h, sub_self, norm_zero]
      exact (hε ν).le
    exact hbound (q.1, (q.2, s)) ⟨hKW ν hq, h⟩ i _ fun N _ ↦
      (hAclose N ν q hq i (hi.trans (le_max_left _ _))).trans (min_le_left _ _)

end TangleGeneral.Continuous
