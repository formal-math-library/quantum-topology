import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic

/-!
# Crossings in families of diagrams

In a smooth family of diagrams the curves are injective uniformly near each parameter, so the
crossings at converging times have crossings as limits, and near each crossing there is exactly
one at each nearby time. Hence the number of crossings, of a curve with itself too, does not
depend on the time; in particular whether there is one.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)

include hΦ hT

/-- The curves of a family are injective near each parameter, uniformly in the time. -/
lemma exists_injOn_family {i : Fin n} {s₀ t : ℝ} (ht : t ∈ paramDomain (isArc i)) :
    ∃ ε > 0, ∀ s, dist s s₀ < ε →
      InjOn (Φ i s) (ball t ε ∩ paramDomain (isArc i)) := by
  obtain ⟨L, hcd, hd, hv⟩ := exists_chart_family hΦ (s₀ := s₀) ht
  set e := extChartAt (𝓡∂ 2) (Φ i s₀ t)
  set D := (univ : Set ℝ) ×ˢ paramDomain (isArc i)
  set F := fun p : ℝ × ℝ => e (Φ i p.1 p.2)
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_paramDomain _)
  obtain ⟨U, hU, hxU, hcU⟩ := hcd.contDiffOn' (m := 1) (by simp) (by simp)
  rw [insert_eq_of_mem (show (s₀, t) ∈ D from ⟨trivial, ht⟩)] at hcU
  have hcont := hcU.continuousOn_fderivWithin (hDu.inter hU) le_rfl
  have hL : fderivWithin ℝ F (D ∩ U) (s₀, t) = L := by
    rw [fderivWithin_inter (hU.mem_nhds hxU)]
    exact hd.fderivWithin (hDu _ ⟨trivial, ht⟩)
  have hc : 0 < ‖L (0, 1)‖ := norm_pos_iff.2 (hv ▸ (hT s₀).2.2.1 i t ht)
  have hnear : ∀ᶠ p in 𝓝[D ∩ U] (s₀, t),
      ‖fderivWithin ℝ F (D ∩ U) p - L‖ ≤ ‖L (0, 1)‖ / 2 := by
    filter_upwards [(hcont _ ⟨⟨trivial, ht⟩, hxU⟩).preimage_mem_nhdsWithin
      (closedBall_mem_nhds _ (half_pos hc))] with p hp
    simpa [hL, dist_eq_norm] using hp
  obtain ⟨δ, hδ, hball⟩ := mem_nhdsWithin_iff.1 hnear
  obtain ⟨δ', hδ', hballU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
  set B := ball (s₀, t) (min δ δ') ∩ D
  have hBU : B ⊆ D ∩ U := fun p hp => ⟨hp.2, hballU (ball_subset_ball (min_le_right _ _) hp.1)⟩
  have hBconv : Convex ℝ B := (convex_ball _ _).inter (convex_univ.prod (convex_paramDomain _))
  refine ⟨min δ δ', lt_min hδ hδ', fun s hs x hx y hy hxy => ?_⟩
  have hmem : ∀ z ∈ ball t (min δ δ') ∩ paramDomain (isArc i), (s, z) ∈ B := fun z hz =>
    ⟨by rw [mem_ball, Prod.dist_eq]; exact max_lt hs hz.1, trivial, hz.2⟩
  have key := hBconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F)
    (f' := fderivWithin ℝ F (D ∩ U)) (φ := L) (C := ‖L (0, 1)‖ / 2)
    (fun q hq => (((hcU.differentiableOn (by simp)) q (hBU hq)).hasFDerivWithinAt).mono hBU)
    (fun q hq => hball ⟨ball_subset_ball (min_le_left _ _) hq.1, hBU hq⟩) (hmem x hx) (hmem y hy)
  have hF : F (s, y) = F (s, x) := congrArg e hxy.symm
  rw [hF, sub_self, zero_sub, norm_neg,
    show (s, y) - (s, x) = (y - x) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul,
    norm_smul (y - x) (L (0, 1)), norm_smul (y - x) ((0 : ℝ), (1 : ℝ)),
    show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one] at key
  by_contra h
  have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
  nlinarith

/-- Crossings at converging times have a crossing as limit, after passing to a subsequence. -/
lemma exists_crossing_limit {σ : ℕ → ℝ} {s₀ : ℝ} (hlim : Tendsto σ atTop (𝓝 s₀))
    {y : ℕ → S.carrier}
    (hy : ∀ m, y m ∈ CurveDiagram.crossingPoints ⟨n, isArc, fun i => Φ i (σ m), hT (σ m)⟩) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ i j, ∃ r v : ℕ → ℝ, ∃ t u,
      Tendsto r atTop (𝓝 t) ∧ Tendsto v atTop (𝓝 u) ∧
      (∀ m, r m ∈ innerDomain (isArc i) ∧ v m ∈ innerDomain (isArc j) ∧
        Φ i (σ (φ m)) (r m) = y (φ m) ∧ Φ j (σ (φ m)) (v m) = y (φ m)) ∧
      t ∈ innerDomain (isArc i) ∧ u ∈ innerDomain (isArc j) ∧ Φ j s₀ u = Φ i s₀ t ∧
      ¬(i = j ∧ ∃ k : ℤ, u = t + k) := by
  have hred : ∀ (k : Fin n) (s : ℝ), ∀ t ∈ innerDomain (isArc k), ∃ m : ℤ,
      t + m ∈ Icc (0 : ℝ) 1 ∧ t + m ∈ innerDomain (isArc k) ∧ Φ k s (t + m) = Φ k s t :=
    fun k s t ht => CurveDiagram.exists_unit_translate (D := ⟨n, isArc, fun i => Φ i s, hT s⟩) k ht
  have hex : ∀ m, ∃ p : (Fin n × Fin n) × ℝ × ℝ, p.2.1 ∈ Icc (0 : ℝ) 1 ∧
      p.2.1 ∈ innerDomain (isArc p.1.1) ∧ p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      p.2.2 ∈ innerDomain (isArc p.1.2) ∧ Φ p.1.1 (σ m) p.2.1 = y m ∧
      Φ p.1.2 (σ m) p.2.2 = y m ∧
      ¬(p.1.1 = p.1.2 ∧ ∃ k : ℤ, p.2.2 = p.2.1 + k) := fun m => by
    obtain ⟨i, j, x, hx, x', hx', he, he', hne⟩ := hy m
    obtain ⟨a, ha, ha', ea⟩ := hred i (σ m) x hx
    obtain ⟨b, hb, hb', eb⟩ := hred j (σ m) x' hx'
    exact ⟨((i, j), x + a, x' + b), ha, ha', hb, hb', ea.trans he, eb.trans he',
      fun ⟨e, k, hk⟩ => hne ⟨e, a + k - b, by
        push_cast; linarith [show x' + (b : ℝ) = x + a + k from hk]⟩⟩
  choose p hp using hex
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_infinite_fiber fun m : ℕ => (p m).1
  rw [Set.infinite_coe_iff] at hij
  set N := Nat.nth fun m => (p m).1 = (i, j)
  have hN : ∀ m, (p (N m)).1 = (i, j) := Nat.nth_mem_of_infinite hij
  obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, φ, hφ, hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun m => (p (N m)).2) fun m => ⟨(hp _).1, (hp _).2.2.1⟩
  have hNφ : StrictMono (N ∘ φ) := (Nat.nth_strictMono hij).comp hφ
  have hprop : ∀ m, (p (N (φ m))).2.1 ∈ innerDomain (isArc i) ∧
      (p (N (φ m))).2.2 ∈ innerDomain (isArc j) ∧
      Φ i (σ (N (φ m))) (p (N (φ m))).2.1 = y (N (φ m)) ∧
      Φ j (σ (N (φ m))) (p (N (φ m))).2.2 = y (N (φ m)) ∧
      ¬(i = j ∧ ∃ k : ℤ, (p (N (φ m))).2.2 = (p (N (φ m))).2.1 + k) := fun m => by
    obtain ⟨-, h2, -, h4, h5, h5', h6⟩ := hp (N (φ m))
    rw [hN (φ m)] at h2 h4 h5 h5' h6
    exact ⟨h2, h4, h5, h5', h6⟩
  have hs : Tendsto (fun m => σ (N (φ m))) atTop (𝓝 s₀) := hlim.comp hNφ.tendsto_atTop
  have hx : Tendsto (fun m => (p (N (φ m))).2.1) atTop (𝓝 t) := hl.fst_nhds
  have hx' : Tendsto (fun m => (p (N (φ m))).2.2) atTop (𝓝 u) := hl.snd_nhds
  refine ⟨N ∘ φ, hNφ, i, j, _, _, t, u, hx, hx', fun m => ⟨(hprop m).1, (hprop m).2.1,
    (hprop m).2.2.1, (hprop m).2.2.2.1⟩, ?_⟩
  have hdom : ∀ (k : Fin n) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → x ∈ paramDomain (isArc k) :=
    fun k x hx => by
      cases isArc k
      · trivial
      · exact hx
  have htu : Φ j s₀ u = Φ i s₀ t := by
    refine tendsto_nhds_unique ?_ ((((hΦ i).continuousOn (s₀, t) ⟨trivial,
        hdom i t ht⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hx,
        .of_forall fun m => ⟨trivial, innerDomain_subset _ (hprop m).1⟩⟩))
    refine ((((hΦ j).continuousOn (s₀, u) ⟨trivial, hdom j u hu⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hx',
        .of_forall fun m => ⟨trivial, innerDomain_subset _ (hprop m).2.1⟩⟩)).congr
      fun m => (hprop m).2.2.2.1.trans (hprop m).2.2.1.symm
  -- the two places cannot tend to one
  have hsame : ∀ k : ℤ, i = j → u = t + k → (isArc i = true → k = 0) → False := by
    rintro k rfl rfl hk
    obtain ⟨ε, hε, hinj⟩ := exists_injOn_family hΦ hT (i := i) (s₀ := s₀) (hdom i t ht)
    have hyk : Tendsto (fun m => (p (N (φ m))).2.2 - k) atTop (𝓝 t) := by
      simpa using hx'.sub_const (k : ℝ)
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := ((hs.eventually_mem (ball_mem_nhds _ hε)).and
      ((hx.eventually_mem (ball_mem_nhds _ hε)).and
        (hyk.eventually_mem (ball_mem_nhds _ hε)))).exists
    obtain ⟨h1, h2, h3, h3', h4⟩ := hprop m
    have hd : (p (N (φ m))).2.2 - k ∈ paramDomain (isArc i) := by
      cases hA : isArc i
      · trivial
      · rw [hA] at h2
        simpa [hk hA] using innerDomain_subset _ h2
    have hper : Φ i (σ (N (φ m))) ((p (N (φ m))).2.2 - k) =
        Φ i (σ (N (φ m))) (p (N (φ m))).2.2 := by
      cases hA : isArc i
      · simpa [sub_eq_add_neg] using ((hT _).periodic hA).int_mul (-k) (p (N (φ m))).2.2
      · simp [hk hA]
    have := hinj _ hm₁ ⟨hm₂, innerDomain_subset _ h1⟩ ⟨hm₃, hd⟩
      (h3.trans (h3'.symm.trans hper.symm))
    exact h4 ⟨rfl, k, by linarith⟩
  rcases mem_innerDomain_or_eq_endParam (hdom i t ht) with hti | ⟨hia, a, rfl⟩
  · rcases mem_innerDomain_or_eq_endParam (hdom j u hu) with huj | ⟨hja, b, rfl⟩
    · refine ⟨hti, huj, htu, fun ⟨e, k, hk⟩ => hsame k e hk fun hA => ?_⟩
      subst e
      rw [hA] at hti huj
      have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hti.1, huj.2]
      have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [hti.2, huj.1]
      rw [Int.cast_lt] at h1 h2
      omega
    · exact absurd (htu ▸ (hT s₀).end_mem_marked hja b) ((hT s₀).notMem_marked hti)
  · obtain ⟨hja, b, rfl⟩ := ((hT s₀).mem_marked_iff (i := j) (hdom j u hu)).1
      (htu.symm ▸ (hT s₀).end_mem_marked hia a)
    by_cases hab : i = j ∧ a = b
    · exact (hsame 0 hab.1 (by simp [hab.2]) fun _ => rfl).elim
    have h3 : Tendsto (fun m => (σ (N (φ m)), (p (N (φ m))).2.1, (p (N (φ m))).2.2)) atTop
        (𝓝[{q | q.2.1 ∈ innerDomain true ∧ q.2.2 ∈ innerDomain true}]
          (s₀, endParam a, endParam b)) :=
      tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds (hx.prodMk_nhds hx'),
        .of_forall fun m => ⟨hia ▸ (hprop m).1, hja ▸ (hprop m).2.1⟩⟩
    obtain ⟨m, hm⟩ := (h3.eventually
      (eventually_not_meets_at_end hΦ hT hia hja hab htu.symm)).exists
    exact absurd ((hprop m).2.2.1.trans (hprop m).2.2.2.1.symm) hm

omit hΦ in
/-- The admissible translate of a parameter near another one. -/
lemma exists_translate {i k : Fin n} {t r : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hr : r ∈ innerDomain (isArc k)) (h : k = i ∧ ∃ m : ℤ, t = r + m) :
    ∃ m : ℤ, t = r + m ∧ ∀ s x, Φ i s (x + m) = Φ k s x := by
  obtain ⟨rfl, m, hm⟩ := h
  cases hA : isArc k
  · exact ⟨m, hm, fun s x => by simpa using ((hT s).periodic hA).int_mul m x⟩
  · rw [hA] at ht hr
    have h1 : ((m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hr.1]
    have h2 : (((-1) : ℤ) : ℝ) < m := by push_cast; linarith [ht.1, hr.2]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : m = 0 := by omega
    exact ⟨0, hm, fun s x => by simp⟩

omit hΦ hT in
/-- Parameters of different places stay so for nearby times. -/
lemma eventually_not_samePlace {i j : Fin n} {τ : ℝ → ℝ × ℝ} {s₀ t u : ℝ}
    (hτ : ContinuousAt τ s₀) (hτ0 : τ s₀ = (t, u)) (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) :
    ∀ᶠ s in 𝓝 s₀, ¬(i = j ∧ ∃ k : ℤ, (τ s).2 = (τ s).1 + k) := by
  by_cases hij : i = j
  · have h0 : (τ s₀).2 - (τ s₀).1 ∈ (range ((↑) : ℤ → ℝ))ᶜ := fun ⟨k, hk⟩ => by
      rw [hτ0] at hk
      exact hne ⟨hij, k, by linarith [show (k : ℝ) = u - t from hk]⟩
    filter_upwards [(hτ.snd.sub hτ.fst).eventually_mem
      (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds h0)]
      with s hs ⟨_, k, hk⟩ using hs ⟨k, by simp [hk]⟩
  · exact .of_forall fun s h => hij h.1

/-- The number of crossings is the same at all times near a given one. -/
private lemma eventually_ncard_crossingPoints_eq (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀,
      (CurveDiagram.crossingPoints ⟨n, isArc, fun i => Φ i s, hT s⟩).ncard =
        (CurveDiagram.crossingPoints ⟨n, isArc, fun i => Φ i s₀, hT s₀⟩).ncard := by
  set C := fun s => CurveDiagram.crossingPoints ⟨n, isArc, fun i => Φ i s, hT s⟩
  have hdata : ∀ x : C s₀, ∃ i j, ∃ t ∈ innerDomain (isArc i), ∃ u ∈ innerDomain (isArc j),
      Φ i s₀ t = x ∧ Φ j s₀ u = Φ i s₀ t ∧ ¬(i = j ∧ ∃ k : ℤ, u = t + k) := fun ⟨x, hx⟩ => by
    obtain ⟨i, j, t, ht, u, hu, e, e', hne⟩ := hx
    exact ⟨i, j, t, ht, u, hu, e, e'.trans e.symm, hne⟩
  choose I J T hT' U hU hTx he hne using hdata
  choose τ hτ hτ0 hcross huniq using fun x : C s₀ =>
    exists_crossing_param hΦ hT (hT' x) (hU x) (he x) (hne x)
  let f : ℝ → C s₀ → S.carrier := fun s x => Φ (I x) s (τ x s).1
  have hfc : ∀ x, ContinuousAt (fun s => f s x) s₀ := fun x => by
    have hn : (univ : Set ℝ) ×ˢ paramDomain (isArc (I x)) ∈ 𝓝 (s₀, T x) :=
      mem_of_superset ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, hT' x⟩)
        (prod_mono subset_rfl (innerDomain_subset _))
    exact ((hΦ (I x)).continuousOn.continuousAt hn).comp_of_eq
      (continuousAt_id.prodMk (hτ x).continuousAt.fst) (by simp [hτ0 x])
  have hf0 : ∀ x, f s₀ x = x := fun x => by simp [f, hτ0 x, hTx x]
  have hfin : (C s₀).Finite := CurveDiagram.finite_crossingPoints _
  have := hfin.to_subtype
  -- the chosen crossings stay crossings and stay apart
  have hmem : ∀ᶠ s in 𝓝 s₀, ∀ x, f s x ∈ C s := by
    refine eventually_all.2 fun x => ?_
    have hsep := eventually_not_samePlace (hτ x).continuousAt (hτ0 x) (hne x)
    filter_upwards [hcross x, hsep] with s ⟨a, b, c⟩ hs
    exact ⟨I x, J x, _, a, _, b, rfl, c, hs⟩
  have hinj : ∀ᶠ s in 𝓝 s₀, Function.Injective (f s) := by
    have : ∀ x y : C s₀, ∀ᶠ s in 𝓝 s₀, f s x = f s y → x = y := fun x y => by
      by_cases hxy : x = y
      · exact .of_forall fun _ _ => hxy
      · filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
          (show (f s₀ x, f s₀ y) ∈ {q : S.carrier × S.carrier | q.1 ≠ q.2} by
            simpa [hf0, Subtype.coe_inj] using hxy) |> ((hfc x).prodMk (hfc y)).preimage_mem_nhds]
          with s hs h
        exact absurd h hs
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (this x)] with s hs x y h
      using hs x y h
  -- and there are no others
  have hsurj : ∀ᶠ s in 𝓝 s₀, C s ⊆ range (f s) := by
    by_contra hcon
    obtain ⟨σ, hσ, hσe⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    simp only [Set.not_subset] at hσe
    choose y hy hyf using hσe
    obtain ⟨φ, hφ, k, l, r, v, t, u, hr, hv, hrv, ht, hu, htu, hne'⟩ :=
      exists_crossing_limit hΦ hT hσ hy
    let x : C s₀ := ⟨Φ k s₀ t, k, l, t, ht, u, hu, rfl, htu, hne'⟩
    have hkx : Φ (I x) s₀ (T x) = Φ k s₀ t := hTx x
    have hcase : ∀ {k : Fin n} {t : ℝ}, t ∈ innerDomain (isArc k) → Φ k s₀ t = x →
        (k = I x ∧ ∃ m : ℤ, T x = t + m) ∨ (k = J x ∧ ∃ m : ℤ, U x = t + m) := by
      intro k t ht hk
      rcases (hT s₀).2.2.2.2.2.2.1 k (I x) (J x) t ht (T x) (hT' x) (U x) (hU x)
        (hk.trans (hTx x).symm) (he x).symm with h | h | h
      · exact .inl h
      · exact absurd h (hne x)
      · exact .inr h
    have hs : Tendsto (fun m => σ (φ m)) atTop (𝓝 s₀) := hσ.comp hφ.tendsto_atTop
    have hgood : ∀ {a b : ℕ → ℝ}, Tendsto a atTop (𝓝 (T x)) → Tendsto b atTop (𝓝 (U x)) →
        (∀ m, Φ (I x) (σ (φ m)) (a m) = y (φ m) ∧ Φ (J x) (σ (φ m)) (b m) = y (φ m)) → False := by
      intro a b ha hb hab
      obtain ⟨m, hm⟩ :=
        ((hs.prodMk_nhds (ha.prodMk_nhds hb)).eventually (huniq x)).exists
      have e := hm ((hab m).2.trans (hab m).1.symm)
      refine hyf (φ m) ⟨x, ?_⟩
      show Φ (I x) _ (τ x (σ (φ m))).1 = _
      rw [← e]
      exact (hab m).1
    rcases hcase ht rfl with h | h <;> rcases hcase hu htu with h' | h'
    · exact hne' ⟨h.1.trans h'.1.symm, h.2.choose - h'.2.choose, by
        push_cast; linarith [h.2.choose_spec, h'.2.choose_spec]⟩
    · obtain ⟨a, ea, pa⟩ := exists_translate hT (hT' x) ht h
      obtain ⟨b, eb, pb⟩ := exists_translate hT (hU x) hu h'
      exact hgood (a := fun m => r m + a) (b := fun m => v m + b) (ea ▸ hr.add_const _)
        (eb ▸ hv.add_const _) fun m =>
          ⟨(pa _ _).trans (hrv m).2.2.1, (pb _ _).trans (hrv m).2.2.2⟩
    · obtain ⟨a, ea, pa⟩ := exists_translate hT (hT' x) hu h'
      obtain ⟨b, eb, pb⟩ := exists_translate hT (hU x) ht h
      exact hgood (a := fun m => v m + a) (b := fun m => r m + b) (ea ▸ hv.add_const _)
        (eb ▸ hr.add_const _) fun m =>
          ⟨(pa _ _).trans (hrv m).2.2.2, (pb _ _).trans (hrv m).2.2.1⟩
    · exact hne' ⟨h.1.trans h'.1.symm, h.2.choose - h'.2.choose, by
        push_cast; linarith [h.2.choose_spec, h'.2.choose_spec]⟩
  filter_upwards [hmem, hinj, hsurj] with s h1 h2 h3
  show (C s).ncard = (C s₀).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    show (C s) = range (f s) from h3.antisymm (range_subset_iff.2 h1),
    Nat.card_range_of_injective h2]

omit hΦ hT in
/-- The number of crossings does not change along a family of diagrams. -/
theorem CurveDiagram.IsFamilyFrom.ncard_crossingPoints {D : CurveDiagram S}
    {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (h : D.IsFamilyFrom Φ) (s : ℝ) :
    (crossingPoints ⟨D.numCurves, D.isArc, fun i => Φ i s, h.2.1 s⟩).ncard =
      D.crossingPoints.ncard := by
  have hc : IsLocallyConstant fun s : ℝ =>
      (crossingPoints ⟨D.numCurves, D.isArc, fun i => Φ i s, h.2.1 s⟩).ncard :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 (eventually_ncard_crossingPoints_eq h.1 h.2.1)
  refine (hc.apply_eq_of_preconnectedSpace s 0).trans ?_
  congr 1
  ext x
  have e : ∀ i, ∀ t ∈ innerDomain (D.isArc i), Φ i 0 t = D.curve i t :=
    fun i t ht => h.2.2 i (innerDomain_subset _ ht)
  constructor
  · rintro ⟨i, j, a, ha, b, hb, ea, eb, hne⟩
    exact ⟨i, j, a, ha, b, hb, (e i a ha).symm.trans ea, (e j b hb).symm.trans eb, hne⟩
  · rintro ⟨i, j, a, ha, b, hb, ea, eb, hne⟩
    exact ⟨i, j, a, ha, b, hb, (e i a ha).trans ea, (e j b hb).trans eb, hne⟩

omit hΦ hT in
/-- Whether the diagrams of a family have crossings does not depend on the time. -/
theorem CurveDiagram.IsFamilyFrom.isCrossingless_iff {D : CurveDiagram S}
    {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (h : D.IsFamilyFrom Φ) (s : ℝ) :
    CurveDiagram.IsCrossingless ⟨D.numCurves, D.isArc, fun i => Φ i s, h.2.1 s⟩ ↔
      D.IsCrossingless := by
  rw [← crossingPoints_eq_empty_iff, ← crossingPoints_eq_empty_iff,
    ← ncard_eq_zero (finite_crossingPoints _), ← ncard_eq_zero (finite_crossingPoints _),
    h.ncard_crossingPoints s]

end Canon.MarkedSurface

end
