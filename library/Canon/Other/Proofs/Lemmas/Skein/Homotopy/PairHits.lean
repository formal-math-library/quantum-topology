import Canon.Other.Proofs.Lemmas.Skein.Homotopy.DelayHit
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily

/-!
# The coincidences of a family in general position

A family of closed curves in general position has finitely many coincidences, up to periods, in a
compact set of times. In a nearby family each coincidence lies near one of these, and near each
there is at most one.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- At `(i, j, s, t, u)` the curves `i` and `j` of the time `s` have one point at the parameters
`t` and `u`, which are not the same parameter. -/
def IsPairHit (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (x : Fin n × Fin n × ℝ × ℝ × ℝ) : Prop :=
  (Φ x.1 (x.2.2.1, x.2.2.2.1)).proj = (Φ x.2.1 (x.2.2.1, x.2.2.2.2)).proj ∧
    ¬(x.1 = x.2.1 ∧ ∃ k : ℤ, x.2.2.2.2 = x.2.2.2.1 + k)

/-- The coincidences at the times of `S`, one for each period. -/
def pairHits (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (S : Set ℝ) :
    Set (Fin n × Fin n × ℝ × ℝ × ℝ) :=
  {x | x.2.2.1 ∈ S ∧ x.2.2.2.1 ∈ Ico (0 : ℝ) 1 ∧ x.2.2.2.2 ∈ Ico (0 : ℝ) 1 ∧ IsPairHit Φ x}

variable {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

lemma pairHits_mono {S T : Set ℝ} (h : S ⊆ T) : pairHits Φ S ⊆ pairHits Φ T :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma IsPairHit.swap {i j : Fin n} {s t u : ℝ} (h : IsPairHit Φ (i, j, s, t, u)) :
    IsPairHit Φ (j, i, s, u, t) :=
  ⟨h.1.symm, fun ⟨e, k, hk⟩ => h.2 ⟨e.symm, -k, by simp only at hk ⊢; push_cast; linarith⟩⟩

lemma IsPairHit.add_intCast (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {i j : Fin n}
    {s t u : ℝ} (h : IsPairHit Φ (i, j, s, t, u)) (k l : ℤ) :
    IsPairHit Φ (i, j, s, t + k, u + l) := by
  have hP : ∀ (i : Fin n) (t : ℝ) (k : ℤ), Φ i (s, t + k) = Φ i (s, t) := fun i t k => by
    simpa using ((hper i s).int_mul k) t
  refine ⟨by simpa only [hP] using h.1, fun ⟨e, m, hm⟩ => h.2 ⟨e, m + k - l, ?_⟩⟩
  simp only at hm ⊢
  push_cast
  linarith

lemma mem_pairHits_fract (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {i j : Fin n}
    {S : Set ℝ} {s t u : ℝ} (hs : s ∈ S) (h : IsPairHit Φ (i, j, s, t, u)) :
    (i, j, s, Int.fract t, Int.fract u) ∈ pairHits Φ S := by
  refine ⟨hs, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
  simpa [Int.fract, sub_eq_add_neg] using h.add_intCast hper (-⌊t⌋) (-⌊u⌋)

variable [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
lemma IsGeneralAt.isRegularPair {i j : Fin n} {s t u : ℝ} (h : IsGeneralAt I Φ (i, s, t))
    (hx : IsPairHit Φ (i, j, s, t, u)) : IsRegularPair I (Φ i) (Φ j) (s, t, u) :=
  (h.2 j u hx.1).resolve_left hx.2

omit [IsManifold I ∞ M] in
/-- A member without coincidences is embedded. -/
lemma isEmbeddedAt_of_forall_not_mem (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {S : Set ℝ}
    {s : ℝ} (hs : s ∈ S) (hno : ∀ x ∈ pairHits Φ S, x.2.2.1 ≠ s) {i : Fin n} {t : ℝ}
    (himm : curveVelocity I (fun u => (Φ i (s, u)).proj) t ≠ 0) : IsEmbeddedAt I Φ (i, s, t) :=
  ⟨himm, fun j u e => by
    by_contra h
    exact hno _ (mem_pairHits_fract hper hs (show IsPairHit Φ (i, j, s, t, u) from ⟨e, h⟩)) rfl⟩

omit [IsManifold I ∞ M] in
/-- An embedded member has no coincidences. -/
lemma not_mem_pairHits_of_isEmbeddedAt {s : ℝ} (h : ∀ i t, IsEmbeddedAt I Φ (i, s, t))
    {x : Fin n × Fin n × ℝ × ℝ × ℝ} {S : Set ℝ} (hx : x ∈ pairHits Φ S) : x.2.2.1 ≠ s := by
  rintro rfl
  exact hx.2.2.2.2 ((h x.1 x.2.2.2.1).2 x.2.1 x.2.2.2.2 hx.2.2.2.1)

variable [FiniteDimensional ℝ E] [T2Space M]

section Near

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {U : Set Θ}
  {G : Fin n → Θ × ℝ × ℝ → TangentBundle I M} {θ₀ : Θ} (hU : IsOpen U)
  (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ (G i) (U ×ˢ univ))
  (hper : ∀ i, ∀ θ ∈ U, ∀ s, Periodic (fun t => G i (θ, s, t)) 1) (h0 : θ₀ ∈ U)

include hU hG hper h0 in
/-- Where a family has no coincidence, neither have the nearby families, nearby. -/
lemma eventually_not_isPairHit {i j : Fin n} {q : ℝ × ℝ × ℝ}
    (himm : curveVelocity I (fun u => (G i (θ₀, q.1, u)).proj) q.2.1 ≠ 0)
    (h : ¬IsPairHit (fun i p => G i (θ₀, p)) (i, j, q)) :
    ∀ᶠ r in 𝓝 (θ₀, q), ¬IsPairHit (fun i p => G i (r.1, p)) (i, j, r.2) := by
  have hat : ∀ (l : Fin n) (p : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ (G l) (θ₀, p) := fun l p =>
    (hG l).contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨h0, trivial⟩)
  by_cases he : (G i (θ₀, q.1, q.2.1)).proj = (G j (θ₀, q.1, q.2.2)).proj
  swap
  · have hc : ContinuousAt (fun r : Θ × ℝ × ℝ × ℝ =>
        ((G i (r.1, r.2.1, r.2.2.1)).proj, (G j (r.1, r.2.1, r.2.2.2)).proj)) (θ₀, q) :=
      ((contMDiffAt_proj_comp (hat i _)).continuousAt.comp_of_eq
        (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.1)) (by fun_prop) rfl).prodMk
      ((contMDiffAt_proj_comp (hat j _)).continuousAt.comp_of_eq
        (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.2)) (by fun_prop) rfl)
    filter_upwards [hc.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds he)]
      with r hr h' using hr h'.1
  obtain ⟨rfl, k, hk⟩ : i = j ∧ ∃ k : ℤ, q.2.2 = q.2.1 + k := not_not.1 fun hne => h ⟨he, hne⟩
  let K : (Θ × ℝ) × ℝ → TangentBundle I M := fun r => G i (r.1.1, r.1.2, r.2)
  have hK : ContMDiffOn 𝓘(ℝ, (Θ × ℝ) × ℝ) I.tangent ∞ K ((U ×ˢ univ) ×ˢ univ) :=
    (hG i).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff.contMDiffOn
      fun r hr => ⟨hr.1.1, trivial⟩
  have hloc := eventually_locally_injective (hU.prod isOpen_univ) hK (θ₀ := (θ₀, q.1))
    ⟨h0, trivial⟩ (t₀ := q.2.1) himm
  have hl : Continuous fun r : Θ × ℝ × ℝ × ℝ => ((r.1, r.2.1), r.2.2.1, r.2.2.2 - k) := by fun_prop
  filter_upwards [(hl.tendsto' (θ₀, q) ((θ₀, q.1), q.2.1, q.2.1) (by simp [hk])).eventually hloc,
    continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0)] with r hr hrU hh
  refine hh.2 ⟨rfl, k, ?_⟩
  have e : (G i (r.1, r.2.1, r.2.2.2 - k)).proj = (G i (r.1, r.2.1, r.2.2.2)).proj := by
    simpa using congrArg TotalSpace.proj
      ((((hper i r.1 hrU r.2.1).int_mul k) (r.2.2.2 - k)).symm)
  have := hr (hh.1.trans e.symm)
  simp only at this ⊢
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] in
include hU hG h0 in
/-- Near a coincidence of a general parameter a nearby family has at most one. -/
lemma exists_ball_pair_unique {x : Fin n × Fin n × ℝ × ℝ × ℝ}
    (hx : IsPairHit (fun i p => G i (θ₀, p)) x)
    (hgen : IsGeneralAt I (fun i p => G i (θ₀, p)) (x.1, x.2.2.1, x.2.2.2.1)) :
    ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ z ∈ Metric.ball x.2.2 δ, ∀ z' ∈ Metric.ball x.2.2 δ,
      IsPairHit (fun i p => G i (θ, p)) (x.1, x.2.1, z) →
      IsPairHit (fun i p => G i (θ, p)) (x.1, x.2.1, z') → z = z' := by
  obtain ⟨i, j, q⟩ := x
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_pair_unique hU (hG i) (hG j) h0 (hgen.isRegularPair hx) hx.1)
  refine ⟨δ, hδ, Filter.eventually_of_mem (Metric.ball_mem_nhds θ₀ hδ)
    fun θ hθ z hz z' hz' h h' => hball (y := (θ, z, z')) ?_ h.1 h'.1⟩
  simp only [Metric.mem_ball] at hθ hz hz'
  simp only [Prod.dist_eq, max_lt_iff] at hz hz' ⊢
  exact ⟨hθ, ⟨hz.1, hz.2.1, hz.2.2⟩, hz'.1, hz'.2.1, hz'.2.2⟩

include hU hG hper h0 in
/-- The parameters near a given one at which a nearby family may have coincidences lie, up to
periods, near a coincidence of the given one. -/
lemma eventually_hit_near {S : Set ℝ} (hS : IsCompact S)
    (hgen : ∀ i, ∀ s ∈ S, ∀ t, IsGeneralAt I (fun i p => G i (θ₀, p)) (i, s, t))
    (δ : Fin n × Fin n × ℝ × ℝ × ℝ → ℝ)
    (hδ : ∀ x ∈ pairHits (fun i p => G i (θ₀, p)) S, 0 < δ x) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ z ∈ pairHits (fun i p => G i (θ, p)) S,
      ∃ x ∈ pairHits (fun i p => G i (θ₀, p)) S, z.1 = x.1 ∧ z.2.1 = x.2.1 ∧ ∃ k l : ℤ,
        (z.2.2.1, z.2.2.2.1 - k, z.2.2.2.2 - l) ∈ Metric.ball x.2.2 (δ x) := by
  have key : ∀ i j, ∀ᶠ θ in 𝓝 θ₀, ∀ q ∈ S ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsPairHit (fun i p => G i (θ, p)) (i, j, q) →
      ∃ x ∈ pairHits (fun i p => G i (θ₀, p)) S, i = x.1 ∧ j = x.2.1 ∧ ∃ k l : ℤ,
        (q.1, q.2.1 - k, q.2.2 - l) ∈ Metric.ball x.2.2 (δ x) := by
    refine fun i j => (hS.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually fun q hq => ?_
    by_cases h : IsPairHit (fun i p => G i (θ₀, p)) (i, j, q)
    · have hx := mem_pairHits_fract (fun i s => hper i θ₀ h0 s) hq.1
        (show IsPairHit (fun i p => G i (θ₀, p)) (i, j, q.1, q.2.1, q.2.2) from h)
      have hl : Continuous fun r : Θ × ℝ × ℝ × ℝ =>
          (r.2.1, r.2.2.1 - ⌊q.2.1⌋, r.2.2.2 - ⌊q.2.2⌋) := by fun_prop
      filter_upwards [hl.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (hδ _ hx))]
        with r hr _ using ⟨_, hx, rfl, rfl, _, _, hr⟩
    · filter_upwards [eventually_not_isPairHit hU hG hper h0 (hgen i q.1 hq.1 q.2.1).1 h]
        with r hr h' using absurd h' hr
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i)] with θ hθ z hz
  exact hθ z.1 z.2.1 z.2.2 ⟨hz.1, Ico_subset_Icc_self hz.2.1, Ico_subset_Icc_self hz.2.2.1⟩
    hz.2.2.2

end Near

variable (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
  (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {S : Set ℝ} (hS : IsCompact S)
  (hgen : ∀ i, ∀ s ∈ S, ∀ t, IsGeneralAt I Φ (i, s, t))

include hΦ hper hS hgen in
/-- A family in general position has finitely many coincidences in a compact set of times. -/
theorem finite_pairHits : (pairHits Φ S).Finite := by
  let G : Fin n → ℝ × ℝ × ℝ → TangentBundle I M := fun i r => Φ i r.2
  have hG : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I.tangent ∞ (G i) (univ ×ˢ univ) := fun i =>
    ((hΦ i).comp contDiff_snd.contMDiff).contMDiffOn
  have key : ∀ i j, ∀ q ∈ S ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ q' in 𝓝 q, IsPairHit Φ (i, j, q') → q' = q := by
    intro i j q hq
    by_cases h : IsPairHit Φ (i, j, q)
    · obtain ⟨δ, hδ, hev⟩ := exists_ball_pair_unique (G := G) isOpen_univ hG (θ₀ := (0 : ℝ))
        trivial (x := (i, j, q)) h (hgen i q.1 hq.1 q.2.1)
      exact Filter.eventually_of_mem (Metric.ball_mem_nhds q hδ) fun q' hq' h' =>
        hev.self_of_nhds q' hq' q (Metric.mem_ball_self hδ) h' h
    · have hl : Continuous fun q' : ℝ × ℝ × ℝ => ((0 : ℝ), q') := by fun_prop
      filter_upwards [(hl.tendsto q).eventually (eventually_not_isPairHit (G := G) isOpen_univ hG
        (fun i _ _ => hper i) (θ₀ := (0 : ℝ)) trivial (hgen i q.1 hq.1 q.2.1).1 h)]
        with q' hq' h' using absurd h' hq'
  refine Set.Finite.subset (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (?_ : ({q | q ∈ S ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ IsPairHit Φ (i, j, q)}).Finite).image
      fun q => (i, j, q))
    fun ⟨i, j, q⟩ ⟨h1, h2, h3, h4⟩ => mem_iUnion₂.2
      ⟨i, j, q, ⟨⟨h1, Ico_subset_Icc_self h2, Ico_subset_Icc_self h3⟩, h4⟩, rfl⟩
  obtain ⟨all, -, hall⟩ := (hS.prod (isCompact_Icc.prod isCompact_Icc)).elim_nhds_subcover _
    (key i j)
  refine all.finite_toSet.subset fun q ⟨hq, hhit⟩ => ?_
  obtain ⟨q₀, hq₀, h⟩ := mem_iUnion₂.1 (hall hq)
  exact (h hhit).symm ▸ hq₀

omit hΦ hper in
include hS in
/-- The coincidences of a nearby family map injectively and closely to those of a family in general
position. -/
theorem eventually_exists_hit_map {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {U : Set Θ} {G : Fin n → Θ × ℝ × ℝ → TangentBundle I M} {θ₀ : Θ} (hU : IsOpen U)
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ (G i) (U ×ˢ univ))
    (hper : ∀ i, ∀ θ ∈ U, ∀ s, Periodic (fun t => G i (θ, s, t)) 1) (h0 : θ₀ ∈ U)
    (hgen : ∀ i, ∀ s ∈ S, ∀ t, IsGeneralAt I (fun i p => G i (θ₀, p)) (i, s, t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, ∃ F : Fin n × Fin n × ℝ × ℝ × ℝ → Fin n × Fin n × ℝ × ℝ × ℝ,
      MapsTo F (pairHits (fun i p => G i (θ, p)) S) (pairHits (fun i p => G i (θ₀, p)) S) ∧
      InjOn F (pairHits (fun i p => G i (θ, p)) S) ∧
      ∀ z ∈ pairHits (fun i p => G i (θ, p)) S, z.1 = (F z).1 ∧ z.2.1 = (F z).2.1 ∧ ∃ k l : ℤ,
        (z.2.2.1, z.2.2.2.1 - k, z.2.2.2.2 - l) ∈ Metric.ball (F z).2.2 ε := by
  classical
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p => G i (θ₀, p) := fun i =>
    (hG i).comp_contMDiff (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨h0, trivial⟩
  have hfin := finite_pairHits hsm (fun i s => hper i θ₀ h0 s) hS hgen
  choose! δ hδ huniq using fun x (hx : x ∈ pairHits (fun i p => G i (θ₀, p)) S) =>
    exists_ball_pair_unique hU hG h0 hx.2.2.2 (hgen x.1 x.2.2.1 hx.1 x.2.2.2.1)
  filter_upwards [hfin.eventually_all.2 huniq, eventually_hit_near hU hG hper h0 hS hgen
    (fun x => min ε (δ x)) fun x hx => lt_min hε (hδ x hx), hU.mem_nhds h0] with θ hu hn hθU
  choose! F hF h1 h2 k l hkl using hn
  refine ⟨F, hF, fun z hz z' hz' e => ?_, fun z hz => ⟨h1 z hz, h2 z hz, k z, l z,
    Metric.ball_subset_ball (min_le_left _ _) (hkl z hz)⟩⟩
  have hrep : ∀ w ∈ pairHits (fun i p => G i (θ, p)) S, IsPairHit (fun i p => G i (θ, p))
      ((F w).1, (F w).2.1, w.2.2.1, w.2.2.2.1 - k w, w.2.2.2.2 - l w) := fun w hw => by
    have := hw.2.2.2.add_intCast (fun i s => hper i θ hθU s) (-k w) (-l w)
    rw [← h1 w hw, ← h2 w hw]
    simpa [sub_eq_add_neg] using this
  have hsub : ∀ w ∈ pairHits (fun i p => G i (θ, p)) S,
      (w.2.2.1, w.2.2.2.1 - k w, w.2.2.2.2 - l w) ∈ Metric.ball (F w).2.2 (δ (F w)) := fun w hw =>
    Metric.ball_subset_ball (min_le_right _ _) (hkl w hw)
  have := hu (F z) (hF z hz) _ (hsub z hz) _ (e ▸ hsub z' hz') (hrep z hz) (by
    rw [e]; exact hrep z' hz')
  simp only [Prod.mk.injEq] at this
  obtain ⟨hs, ht, hv⟩ := this
  refine Prod.ext ((h1 z hz).trans (e ▸ (h1 z' hz').symm)) (Prod.ext
    ((h2 z hz).trans (e ▸ (h2 z' hz').symm)) (Prod.ext hs (Prod.ext ?_ ?_)))
  · exact eq_of_mem_Ico_of_sub_eq_int hz'.2.1 hz.2.1 (m := k z - k z') (by push_cast; linarith)
  · exact eq_of_mem_Ico_of_sub_eq_int hz'.2.2.1 hz.2.2.1 (m := l z - l z')
      (by push_cast; linarith)

end Canon.Skein
