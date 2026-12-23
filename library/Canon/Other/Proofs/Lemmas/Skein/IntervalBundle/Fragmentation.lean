import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowMove
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Family

/-!
# Fragmentation of an isotopy into window moves

In a smooth family of framed links over interior points, let the time be advanced by small steps,
each step on one small interval of the parameter of one component, with a periodic partition of
unity. The finitely many links so obtained are joined by window moves, so an invariant of window
moves takes equal values at both ends as soon as all these links are in the domain of the
invariant. This works uniformly for all small values of a further parameter of the family.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

/-- A periodic smooth partition of unity of the line, each member of which lives near the
translates of one point by the period. -/
theorem exists_periodic_partition_line {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (b : Fin N → ℝ) (ρ : Fin N → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (ρ j)) ∧
      (∀ j, Periodic (ρ j) 1) ∧ (∀ j t, 0 ≤ ρ j t) ∧ (∀ t, ∑ j, ρ j t = 1) ∧
      ∀ j t, ρ j t ≠ 0 → ∃ k : ℤ, |t - k - b j| < δ := by
  classical
  choose g hg hper hpos hcentre hsupp using fun b : ℝ => Skein.exists_periodic_bump hδ b
  obtain ⟨S, -, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun b => {t | 0 < g b t}) fun b _ =>
      (isOpen_lt continuous_const (hg b).continuous).mem_nhds (hcentre b)
  let b : Fin S.card → ℝ := fun j => (S.equivFin.symm j).1
  have hden : ∀ t, 0 < ∑ j, g (b j) t := fun t => by
    obtain ⟨c, hc, hct⟩ := mem_iUnion₂.1
      (hS (show Int.fract t ∈ _ from ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩))
    refine Finset.sum_pos' (fun j _ => hpos _ _) ⟨S.equivFin ⟨c, hc⟩, Finset.mem_univ _, ?_⟩
    have := (hper c).int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    simpa [b, this] using hct
  refine ⟨S.card, b, fun j t => g (b j) t / ∑ k, g (b k) t,
    fun j => (hg _).div (ContDiff.sum fun k _ => hg _) fun t => (hden t).ne',
    fun j t => by simp only [hper _ t], fun j t => div_nonneg (hpos _ _) (hden t).le,
    fun t => by rw [← Finset.sum_div, div_self (hden t).ne'], fun j t h => ?_⟩
  exact hsupp _ t (subset_tsupport _ fun h' => h (by simp [h']))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {n : ℕ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A path of parameters of a family whose members are links over interior points is a move in
one window, when each parameter of the curves rests along it or stays over a compact part of the
window. -/
theorem isWindowMove_segment {U : Set Z} {G : Fin n → Z × ℝ → TangentBundle J M}
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Z × ℝ) J.tangent ∞ (G i) (U ×ˢ univ))
    (hband : ∀ z ∈ U, IsFramedLinkBand fun i t => G i (z, t))
    (hint : ∀ i t, ∀ z ∈ U, J.IsInteriorPoint (G i (z, t)).proj) {q q' : Z}
    (hseg : segment ℝ q q' ⊆ U) (hq : q ∈ U) (hq' : q' ∈ U) (W : FibreWindow I o p) {K : Set F}
    (hK : IsCompact K) (hKW : K ⊆ range W.base)
    (h : ∀ i t, (∀ z ∈ segment ℝ q q', G i (z, t) = G i (q, t)) ∨
      ∀ z ∈ segment ℝ q q', p (G i (z, t)).proj ∈ K) :
    IsWindowMoveWith W (⟨n, fun i t => G i (q, t), hband q hq⟩ : FramedLink J M)
      ⟨n, fun i t => G i (q', t), hband q' hq'⟩ := by
  let γ : ℝ → Z := fun a => (1 - Real.smoothTransition a) • q + Real.smoothTransition a • q'
  have hγ : ∀ a, γ a ∈ segment ℝ q q' := fun a => ⟨_, _,
    sub_nonneg.2 (Real.smoothTransition.le_one a), Real.smoothTransition.nonneg a,
    sub_add_cancel _ _, rfl⟩
  have hγd : ContDiff ℝ ∞ γ :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  refine ⟨K, fun i a => G i (γ a.1, a.2), Equiv.refl _, hK, hKW, ⟨fun i => ?_,
    fun a => hband _ (hseg (hγ a))⟩, fun i t => ?_, fun i t => ?_,
    fun i a t => hint i t _ (hseg (hγ a)), fun i t => ?_⟩
  · exact (hG i).comp_contMDiff ((hγd.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      fun a => ⟨hseg (hγ a.1), trivial⟩
  · simp [γ, Real.smoothTransition.zero]
  · simp [γ, Real.smoothTransition.one]
  · exact (h i t).imp (fun h' a => h' _ (hγ a)) fun h' a => h' _ (hγ a)

variable [T2Space M]

/-- **Fragmentation.** In a family of curves over interior points, defined for all small values
of a parameter and giving framed links at all times at the value zero, in which each piece of the
curves rests or is over an allowed window, there are finitely many time functions on the
components such that, for all small values of the parameter, the members at these times are
framed links and an invariant of moves in allowed windows on a class of links containing all of
them takes the same value at the times zero and one. -/
theorem exists_fragmentation {G : Fin n → (ℝ × ℝ) × Z → TangentBundle J M} {V : Set Z}
    (hV : IsOpen V) (h0 : (0 : Z) ∈ V)
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Z) J.tangent ∞ (G i) (univ ×ˢ V))
    (hper : ∀ i s z, Periodic (fun t => G i ((s, t), z)) 1)
    (hband : ∀ s ∈ Icc (0 : ℝ) 1, IsFramedLinkBand fun i t => G i ((s, t), 0))
    (hint : ∀ i q, ∀ z ∈ V, J.IsInteriorPoint (G i (q, z)).proj) (hp : Continuous p)
    (P₀ : FibreWindow I o p → Prop)
    (hwin : ∀ i (q : ℝ × ℝ),
      (∀ᶠ t in 𝓝 q.2, ∀ s, ∀ z ∈ V, G i ((s, t), z) = G i ((0, t), 0)) ∨
        ∃ W : FibreWindow I o p, P₀ W ∧ p (G i (q, 0)).proj ∈ range W.base ∧
          IsOpen (range W.base)) :
    ∃ S : Set (Fin n → ℝ → ℝ), S.Finite ∧
      (∀ σ ∈ S, ∀ i, ContDiff ℝ ∞ (σ i) ∧ Periodic (σ i) 1 ∧ ∀ t, σ i t ∈ Icc (0 : ℝ) 1) ∧
      (fun _ _ => 0) ∈ S ∧ (fun _ _ => 1) ∈ S ∧
      ∀ᶠ z in 𝓝 (0 : Z), (∀ σ ∈ S, IsFramedLinkBand fun i t => G i ((σ i t, t), z)) ∧
        ∀ {α : Type*} (g : FramedLink J M → α) (P : FramedLink J M → Prop),
        (∀ W, P₀ W → ∀ L L', P L → P L' → IsWindowMoveWith W L L' → g L = g L') →
        (∀ σ ∈ S, ∃ h : IsFramedLinkBand fun i t => G i ((σ i t, t), z),
          P ⟨n, _, h⟩) →
        ∀ (h₀ : IsFramedLinkBand fun i t => G i ((0, t), z))
          (h₁ : IsFramedLinkBand fun i t => G i ((1, t), z)), g ⟨n, _, h₀⟩ = g ⟨n, _, h₁⟩ := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  have hcont : ∀ i q, ∀ z ∈ V, ContinuousAt (fun x => (G i x).proj) (q, z) := fun i q z hz =>
    (FiberBundle.continuous_proj E' _).continuousAt.comp
      ((hG i).contMDiffAt ((isOpen_univ.prod hV).mem_nhds ⟨trivial, hz⟩)).continuousAt
  -- windows near each point of the strip
  have hspot : ∀ c : Fin n × ℝ × ℝ, ∃ ε : ℝ, 0 < ε ∧
      ((∀ q z, dist q c.2 < 2 * ε → z ∈ V → G c.1 (q, z) = G c.1 ((0, q.2), 0)) ∨
        ∃ (W : FibreWindow I o p) (K : Set M), P₀ W ∧ IsCompact K ∧ p '' K ⊆ range W.base ∧
          ∀ q z, dist q c.2 < 2 * ε → dist z 0 < ε → (G c.1 (q, z)).proj ∈ K) := by
    rintro ⟨i, c⟩
    rcases hwin i c with hrest | ⟨W, hW₀, hy, hW⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hrest
      refine ⟨ε / 2, half_pos hε, .inl fun q z hq hz => hball ?_ q.1 z hz⟩
      exact ((le_max_right _ _).trans_eq (Prod.dist_eq).symm).trans_lt (by linarith)
    obtain ⟨K, hKc, hK, hKU⟩ := exists_compact_subset (hW.preimage hp)
      (show (G i (c, 0)).proj ∈ p ⁻¹' range W.base from hy)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcont i c 0 h0).eventually_mem (isOpen_interior.mem_nhds hK))
    refine ⟨ε / 2, half_pos hε, .inr ⟨W, K, hW₀, hKc, image_subset_iff.2 hKU, fun q z hq hz =>
      interior_subset (hball ?_)⟩⟩
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hq (by linarith)) (by linarith)
  choose ε hε hspot using hspot
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := Fin n)).prod (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))).elim_finite_subcover
    (fun c => {c.1} ×ˢ Metric.ball c.2 (ε c))
    (fun c => (isOpen_discrete _).prod Metric.isOpen_ball)
    fun c _ => mem_iUnion.2 ⟨c, rfl, Metric.mem_ball_self (hε c)⟩
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ c ∈ C, δ ≤ ε c := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨C.inf' hne ε, (Finset.lt_inf'_iff hne).2 fun c _ => hε c,
        fun c hc => Finset.inf'_le ε hc⟩
  have hnear : ∀ (i : Fin n) (q₀ : ℝ × ℝ), q₀.1 ∈ Icc (0 : ℝ) 1 →
      (∀ (q : ℝ × ℝ) (k : ℤ) (z : Z), dist (q.1, q.2 - k) q₀ < δ → z ∈ V →
        G i (q, z) = G i ((0, q.2), 0)) ∨
      ∃ (W : FibreWindow I o p) (K : Set M), P₀ W ∧ IsCompact K ∧ p '' K ⊆ range W.base ∧
        ∀ (q : ℝ × ℝ) (k : ℤ) (z : Z), dist (q.1, q.2 - k) q₀ < δ → dist z 0 < δ →
          (G i (q, z)).proj ∈ K := by
    intro i q₀ hq₀
    obtain ⟨c, hc, hci, hcb⟩ := mem_iUnion₂.1
      (hC (show (i, q₀.1, Int.fract q₀.2) ∈ _ from ⟨trivial, hq₀, Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩))
    obtain rfl : i = c.1 := hci
    have e : ∀ (a t : ℝ) (k : ℤ) z, G c.1 ((a, t - k - ⌊q₀.2⌋), z) = G c.1 ((a, t), z) := by
      intro a t k z
      have := (hper c.1 a z).sub_int_mul_eq (x := t) (k + ⌊q₀.2⌋)
      simpa [sub_sub] using this
    have hclose : ∀ (q : ℝ × ℝ) (k : ℤ), dist (q.1, q.2 - k) q₀ < δ →
        dist (q.1, q.2 - k - ⌊q₀.2⌋) c.2 < 2 * ε c := by
      intro q k hq
      calc dist (q.1, q.2 - k - ⌊q₀.2⌋) c.2
          ≤ dist (q.1, q.2 - k - ⌊q₀.2⌋) (q₀.1, Int.fract q₀.2) +
            dist (q₀.1, Int.fract q₀.2) c.2 := dist_triangle _ _ _
        _ < δ + ε c := by
          refine add_lt_add_of_le_of_lt (le_of_lt ?_) hcb
          have e2 : dist (q.1, q.2 - k - ⌊q₀.2⌋) (q₀.1, Int.fract q₀.2) =
              dist (q.1, q.2 - k) q₀ := by
            simp only [Prod.dist_eq, Real.dist_eq, Int.fract]
            ring_nf
          rwa [e2]
        _ ≤ 2 * ε c := by linarith [hδC c hc]
    rcases hspot c with hrest | ⟨W, K, hW₀, hKc, hKW, hwinK⟩
    · refine .inl fun q k z hq hz => ?_
      rw [← e q.1 q.2 k z, ← e 0 q.2 k 0]
      exact hrest _ z (hclose q k hq) hz
    · exact .inr ⟨W, K, hW₀, hKc, hKW, fun q k z hq hz =>
        e q.1 q.2 k z ▸ hwinK _ z (hclose q k hq) (lt_of_lt_of_le hz (hδC c hc))⟩
  obtain ⟨N, b, ρ, hρ, hρper, hρ0, hρ1, hρs⟩ := exists_periodic_partition_line hδ
  -- times, corrections and the parameter together give framed links when they are small
  let τ : ℝ × (Fin n → Fin N → ℝ) → Fin n → ℝ → ℝ := fun a i t => a.1 + ∑ j, a.2 i j * ρ j t
  have hτ : ∀ i, ContDiff ℝ ∞ fun a : (ℝ × (Fin n → Fin N → ℝ)) × ℝ => τ a.1 i a.2 := fun i =>
    (contDiff_fst.comp contDiff_fst).add (ContDiff.sum fun j _ =>
      (((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin N → ℝ) i).comp
        (contDiff_snd.comp contDiff_fst)))).mul ((hρ j).comp contDiff_snd))
  have hτper : ∀ a i, Periodic (τ a i) 1 := fun a i t => by simp only [τ, hρper _ t]
  let Ĝ : Fin n → ((ℝ × (Fin n → Fin N → ℝ)) × Z) × ℝ → TangentBundle J M := fun i a =>
    G i ((τ a.1.1 i a.2, a.2), a.1.2)
  have hĜ : ∀ i, ContMDiffOn 𝓘(ℝ, ((ℝ × (Fin n → Fin N → ℝ)) × Z) × ℝ) J.tangent ∞ (Ĝ i)
      ((univ ×ˢ V) ×ˢ univ) := fun i =>
    (hG i).comp ((((hτ i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
      contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)).contMDiff.contMDiffOn
      fun a ha => ⟨trivial, ha.1.2⟩
  have hlink : ∀ᶠ w : (Fin n → Fin N → ℝ) × Z in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      IsFramedLinkBand fun i t => Ĝ i (((s, w.1), w.2), t) := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (x₀ := (0 : (Fin n → Fin N → ℝ) × Z))
      (P := fun w s => IsFramedLinkBand fun i t => Ĝ i (((s, w.1), w.2), t)) fun s hs => ?_
    have h := Skein.eventually_isFramedLinkBand (isOpen_univ.prod hV) hĜ
      (fun i a _ t => by
        show G i ((τ a.1 i (t + 1), t + 1), a.2) = G i ((τ a.1 i t, t), a.2)
        rw [hτper a.1 i t]
        exact hper i _ a.2 t)
      (θ₀ := ((s, 0), 0)) ⟨trivial, h0⟩ (by simpa [Ĝ, τ] using hband s hs)
    exact ((((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))).tendsto' ((0 : (Fin n → Fin N → ℝ) × Z), s) _
        rfl).eventually h
  obtain ⟨η, hη, hηlink⟩ := Metric.eventually_nhds_iff.1 hlink
  obtain ⟨T, hT⟩ := exists_nat_gt (max (1 / η) (1 / δ))
  have hT0 : (0 : ℝ) < T := (one_div_pos.2 hδ).trans_le (le_max_right _ _) |>.trans hT
  have hTη : 1 / (T : ℝ) < η := (one_div_lt hT0 hη).2 ((le_max_left _ _).trans_lt hT)
  have hTδ : 1 / (T : ℝ) < δ := (one_div_lt hT0 hδ).2 ((le_max_right _ _).trans_lt hT)
  -- the staircase
  let c : ℕ → Fin n → Fin N → ℝ := fun l i j =>
    if (finProdFinEquiv (i, j) : ℕ) < l then 1 / T else 0
  have hc : ∀ l i j, c l i j ∈ Icc (0 : ℝ) (1 / T) := fun l i j => by
    simp only [c]; split_ifs <;> simp [hT0.le]
  let times : ℕ × ℕ → Fin n → ℝ → ℝ := fun a => τ ((a.1 : ℝ) / T, c a.2)
  have hk : ∀ k : ℕ, k < T → (k : ℝ) / T ∈ Icc (0 : ℝ) 1 ∧ (k : ℝ) / T + 1 / T ≤ 1 := fun k hk => by
    have h1 : ((k : ℝ) + 1) / T ≤ 1 := (div_le_one hT0).2 (by exact_mod_cast hk)
    have h2 : (0 : ℝ) ≤ 1 / T := by positivity
    rw [add_div] at h1
    exact ⟨⟨by positivity, by linarith⟩, h1⟩
  have hsum : ∀ l i t, (∑ j, c l i j * ρ j t) ∈ Icc (0 : ℝ) (1 / T) := fun l i t =>
    ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hc l i j).1 (hρ0 j t),
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc l i j).2 (hρ0 j t)).trans
        (by rw [← Finset.mul_sum, hρ1, mul_one])⟩
  have hzero : times (0, 0) = fun _ _ => 0 := by funext i t; simp [times, τ, c]
  have hfull : ∀ k, times (k, n * N) = times (k + 1, 0) := fun k => by
    funext i t
    simp only [times, τ, c, Fin.is_lt, if_true, Nat.not_lt_zero, if_false, zero_mul,
      Finset.sum_const_zero, ← Finset.mul_sum, hρ1, mul_one]
    push_cast
    ring
  have hone : times (T, 0) = fun _ _ => 1 := by
    funext i t; simp [times, τ, c, div_self hT0.ne']
  refine ⟨times '' {a | a.1 < T ∧ a.2 ≤ n * N} ∪ {fun _ _ => 0, fun _ _ => 1},
    (((finite_Iio T).prod (finite_Iic (n * N))).image times).union ((finite_singleton _).insert _),
    fun σ hσ i => ?_, .inr (.inl rfl), .inr (.inr rfl), ?_⟩
  · rcases hσ with ⟨⟨k, l⟩, ⟨hkT, -⟩, rfl⟩ | rfl | rfl
    · refine ⟨(hτ i).comp (contDiff_const.prodMk contDiff_id), hτper _ i, fun t => ?_⟩
      have h1 := hk k hkT
      have h2 := hsum l i t
      exact ⟨add_nonneg h1.1.1 h2.1, by linarith [h2.2, h1.2]⟩
    · exact ⟨contDiff_const, fun _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨contDiff_const, fun _ => rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Z) (lt_min hη hδ), hV.mem_nhds h0] with z hz hzV
  rw [Metric.mem_ball, lt_min_iff] at hz
  let U : Set ((ℝ × (Fin n → Fin N → ℝ)) × Z) :=
    {a | a.1.1 ∈ Icc (0 : ℝ) 1 ∧ dist a.1.2 0 < η ∧ a.2 = z}
  have hbandU : ∀ a ∈ U, IsFramedLinkBand fun i t => Ĝ i (a, t) := by
    rintro ⟨⟨s, w⟩, z'⟩ ⟨hs, hw, rfl⟩
    exact hηlink (y := (w, z')) (by
      rw [show (0 : (Fin n → Fin N → ℝ) × Z) = (0, 0) from rfl, Prod.dist_eq]
      exact max_lt hw hz.1) s hs
  have hU : ∀ k l, k < T → ((((k : ℝ) / T), c l), z) ∈ U := fun k l hkT => by
    refine ⟨(hk k hkT).1, (lt_of_le_of_lt ?_ hTη), rfl⟩
    refine (dist_pi_le_iff (by positivity)).2 fun i =>
      (dist_pi_le_iff (by positivity)).2 fun j => ?_
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (hc l i j).1]
    exact (hc l i j).2
  refine ⟨fun σ hσ => ?_, fun {α} g P hinv hall h₀ h₁ => ?_⟩
  · have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsFramedLinkBand fun i t => G i ((s, t), z) := fun s hs => by
      simpa [Ĝ, τ] using hbandU ((s, 0), z) ⟨hs, by simpa using hη, rfl⟩
    rcases hσ with ⟨⟨k, l⟩, ⟨hkT, -⟩, rfl⟩ | rfl | rfl
    · exact hbandU _ (hU k l hkT)
    · exact hs 0 ⟨le_rfl, zero_le_one⟩
    · exact hs 1 ⟨zero_le_one, le_rfl⟩
  let L : ∀ σ : Fin n → ℝ → ℝ, (IsFramedLinkBand fun i t => G i ((σ i t, t), z)) →
      FramedLink J M := fun σ h => ⟨n, _, h⟩
  have hstep : ∀ k < T, ∀ l, l < n * N → ∀ h h', P (L (times (k, l)) h) →
      P (L (times (k, l + 1)) h') → g (L (times (k, l)) h) = g (L (times (k, l + 1)) h') := by
    intro k hkT l hl h h' hP hP'
    obtain ⟨⟨i₀, j₀⟩, hij⟩ := (finProdFinEquiv (m := n) (n := N)).surjective ⟨l, hl⟩
    have hne : ∀ i j, (i, j) ≠ (i₀, j₀) → c (l + 1) i j = c l i j := fun i j hj => by
      have hne : (finProdFinEquiv (i, j) : ℕ) ≠ l := fun e => hj
        (finProdFinEquiv.injective ((Fin.ext e).trans hij.symm))
      simp only [c, Nat.lt_succ_iff_lt_or_eq, hne, or_false]
    have hdist : ∀ m t (k' : ℤ), |t - k' - b j₀| < δ →
        dist (((k : ℝ) / T + ∑ j, c m i₀ j * ρ j t), t - k') ((k : ℝ) / T, b j₀) < δ :=
      fun m t k' hk' => by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
          abs_of_nonneg (hsum m i₀ t).1]
        exact max_lt ((hsum m i₀ t).2.trans_lt hTδ) hk'
    rcases hnear i₀ ((k : ℝ) / T, b j₀) (hk k hkT).1 with hrest | ⟨W, K, hW₀, hKc, hKW, hc₀⟩
    · -- where the moved interval rests the two links are the same
      refine congrArg g ?_
      have hfun : (fun i t => G i ((times (k, l) i t, t), z)) =
          fun i t => G i ((times (k, l + 1) i t, t), z) := by
        funext i t
        by_cases hmove : i = i₀ ∧ ρ j₀ t ≠ 0
        · obtain ⟨rfl, hρt⟩ := hmove
          obtain ⟨k', hk'⟩ := hρs j₀ t hρt
          rw [hrest (times (k, l) i t, t) k' z (hdist l t k' hk') hzV,
            hrest (times (k, l + 1) i t, t) k' z (hdist (l + 1) t k' hk') hzV]
        · congr 3
          simp only [times, τ, add_right_inj]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : (i, j) = (i₀, j₀)
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hj
            simp [not_not.1 fun h => hmove ⟨rfl, h⟩]
          · rw [hne i j hj]
      simp only [L, hfun]
    refine hinv W hW₀ _ _ hP hP' ?_
    have hq := hU k l hkT
    have hq' := hU k (l + 1) hkT
    refine isWindowMove_segment (G := Ĝ) (q := (((k : ℝ) / T, c l), z))
      (q' := (((k : ℝ) / T, c (l + 1)), z))
      (fun i => (hĜ i).mono (prod_mono (fun a (ha : a ∈ U) => ⟨trivial, ha.2.2 ▸ hzV⟩) le_rfl))
      hbandU
      (fun i t a ha => hint i _ _ (ha.2.2 ▸ hzV)) ?_ hq hq' W (hKc.image hp) hKW
      fun i t => ?_
    · rintro _ ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        rw [← add_mul, huv, one_mul]
        exact (hk k hkT).1
      · have := (convex_ball (0 : Fin n → Fin N → ℝ) η) hq.2.1 hq'.2.1 hu hv huv
        simpa using this
      · simp only [Prod.smul_snd, Prod.snd_add]
        rw [← add_smul, huv, one_smul]
    by_cases hmove : i = i₀ ∧ ρ j₀ t ≠ 0
    · obtain ⟨rfl, hρt⟩ := hmove
      refine .inr fun a ha => mem_image_of_mem p ?_
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := ha
      obtain ⟨m, hm⟩ := hρs j₀ t hρt
      simp only [Ĝ, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add]
      rw [← add_smul u v z, huv, one_smul]
      refine hc₀ _ m z ?_ hz.2
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ hm
      simp only [τ, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.smul_fst, Prod.fst_add]
      rw [← add_mul, huv, one_mul, add_sub_cancel_left]
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := hsum l i t
      have h2 := hsum (l + 1) i t
      rw [abs_of_nonneg (add_nonneg (mul_nonneg hu h1.1) (mul_nonneg hv h2.1))]
      exact lt_of_le_of_lt (by
        calc _ ≤ u * (1 / T) + v * (1 / T) :=
              add_le_add (mul_le_mul_of_nonneg_left h1.2 hu) (mul_le_mul_of_nonneg_left h2.2 hv)
          _ = 1 / T := by rw [← add_mul, huv, one_mul]) hTδ
    · refine .inl fun a ha => ?_
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := ha
      simp only [Ĝ, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add]
      rw [← add_smul u v z, huv, one_smul]
      congr 3
      simp only [τ, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.smul_fst, Prod.fst_add]
      rw [← add_mul, huv, one_mul, add_right_inj]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (i, j) = (i₀, j₀)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hj
        simp [not_not.1 fun h => hmove ⟨rfl, h⟩]
      · rw [hne i j hj, ← add_mul u v, huv, one_mul]
  have hmem : ∀ k < T, ∀ l ≤ n * N, ∃ h, P (L (times (k, l)) h) := fun k hkT l hl =>
    hall _ (.inl ⟨(k, l), ⟨hkT, hl⟩, rfl⟩)
  have heq : ∀ {σ σ' : Fin n → ℝ → ℝ} (e : σ = σ') (h h'), g (L σ h) = g (L σ' h') := by
    rintro σ _ rfl h h'; rfl
  have hblock : ∀ k < T, ∀ l ≤ n * N, ∀ h h', g (L (times (k, 0)) h) = g (L (times (k, l)) h') := by
    intro k hkT l
    induction l with
    | zero => exact fun _ h h' => heq rfl h h'
    | succ l ih =>
      intro hl h h'
      obtain ⟨hm, hP⟩ := hmem k hkT l (by omega)
      obtain ⟨hm', hP'⟩ := hmem k hkT (l + 1) hl
      exact (ih (by omega) h hm).trans (hstep k hkT l hl hm h' hP hP')
  have hall' : ∀ k ≤ T, ∀ h h', g (L (times (0, 0)) h) = g (L (times (k, 0)) h') := by
    intro k
    induction k with
    | zero => exact fun _ h h' => heq rfl h h'
    | succ k ih =>
      intro hkT h h'
      obtain ⟨hm, -⟩ := hmem k (by omega) 0 (Nat.zero_le _)
      obtain ⟨hm', -⟩ := hmem k (by omega) (n * N) le_rfl
      exact (ih (by omega) h hm).trans ((hblock k (by omega) _ le_rfl hm hm').trans
        (heq (hfull k) hm' h'))
  exact hall' T le_rfl (hzero ▸ h₀) (hone ▸ h₁) |> fun e =>
    (heq hzero.symm h₀ _).trans (e.trans (heq hone _ h₁))

end Canon.FramedLink
