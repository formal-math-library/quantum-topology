import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes

/-!
# Separating simultaneous hits

A family of framed links that meets finitely many closed curves regularly, all at one time, can be
changed inside the time interval so that one of the hits comes later and nothing else changes.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {ι : Type*} {k : ι → ℝ → M}
  {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

omit [IsManifold I ∞ M] in
lemma hits_mono {S T : Set ℝ} (hST : S ⊆ T) : hits Φ k S ⊆ hits Φ k T :=
  fun _ hx => ⟨hST hx.1, hx.2⟩

/-- Every hit gives one within a period. -/
lemma mem_hits_fract (hΦ : IsSmoothFamily Φ) (hk : ∀ j, Periodic (k j) 1) {S : Set ℝ} {i : Fin n}
    {j : ι} {s t u : ℝ} (hs : s ∈ S) (e : (Φ i (s, t)).proj = k j u) :
    (i, j, s, Int.fract t, Int.fract u) ∈ hits Φ k S := by
  refine ⟨hs, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
  have h₁ : Φ i (s, Int.fract t) = Φ i (s, t) := by
    simpa only [mul_one, Int.self_sub_floor] using
      ((hΦ.2 s).periodic i).sub_int_mul_eq (x := t) ⌊t⌋
  have h₂ : k j (Int.fract u) = k j u := by
    simpa only [mul_one, Int.self_sub_floor] using (hk j).sub_int_mul_eq (x := u) ⌊u⌋
  exact (congrArg TotalSpace.proj h₁).trans (e.trans h₂.symm)

/-- Two points of one period that are congruent are equal. -/
lemma eq_of_mem_Ico_of_sub_eq_int {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {m : ℤ} (h : t = s + m) : t = s := by
  have h1 : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h2 : (-1 : ℝ) < m := by linarith [hs.2, ht.1]
  norm_cast at h1 h2
  obtain rfl : m = 0 := by omega
  simpa using h

variable [FiniteDimensional ℝ E] [T2Space M] [Finite ι]

/-- When all hits in a time interval are regular and simultaneous, any one of them can be delayed
without changing the family at the ends of the interval or producing further hits. -/
theorem exists_delayed (hΦ : IsSmoothFamily Φ) (hk : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j)) {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hreg : IsRegularOn Φ k (Icc a b))
    (hall : ∀ x ∈ hits Φ k (Icc a b), x.2.2.1 = s₀) {i₀ : Fin n} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) :
    ∃ Ψ, IsSmoothFamily Ψ ∧ (∀ i t, Ψ i (a, t) = Φ i (a, t) ∧ Ψ i (b, t) = Φ i (b, t)) ∧
      IsRegularOn Ψ k (Icc a b) ∧ ∃ c, 0 < c ∧
        hits Ψ k (Icc a b) = (fun x : Fin n × ι × ℝ × ℝ × ℝ => (x.1, x.2.1,
          if x.1 = i₀ ∧ x.2.2.2.1 = t₀ then s₀ + c else s₀, x.2.2.2)) '' hits Φ k (Icc a b) := by
  classical
  have hfin := finite_hits hΦ hk isCompact_Icc hreg
  -- the radius of the bump separates the hit from the others
  obtain ⟨r, hr, hra, hrb, hsep⟩ : ∃ r, 0 < r ∧ 4 * r < s₀ - a ∧ 4 * r < b - s₀ ∧
      ∀ x ∈ hits Φ k (Icc a b), x.2.2.2.1 ≠ t₀ →
        2 * r < |Real.sin (Real.pi * (x.2.2.2.1 - t₀))| := by
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 4 * r < s₀ - a ∧ 4 * r < b - s₀ ∧
        ∀ x ∈ hits Φ k (Icc a b), x.2.2.2.1 ≠ t₀ →
          2 * r < |Real.sin (Real.pi * (x.2.2.2.1 - t₀))| := by
      refine ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).eventually_lt_const
        (sub_pos.2 hs₀.1) |>.and (((continuous_const.mul continuous_id).tendsto' 0 0
          (mul_zero _)).eventually_lt_const (sub_pos.2 hs₀.2) |>.and
            ((hfin.eventually_all).2 fun x hx => ?_))
      by_cases h : x.2.2.2.1 = t₀
      · exact .of_forall fun r h' => absurd h h'
      refine (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).eventually_lt_const
        (abs_pos.2 fun hz => h ?_)).mono fun r hr _ => hr
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hz
      refine eq_of_mem_Ico_of_sub_eq_int ht₀ hx.2.1 (m := m) ?_
      have : (m : ℝ) = x.2.2.2.1 - t₀ :=
        mul_left_cancel₀ Real.pi_ne_zero ((mul_comm _ _).trans hm)
      linarith
    obtain ⟨r, ⟨h₁, h₂, h₃⟩, hr⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact ⟨r, hr, h₁, h₂, h₃⟩
  -- the families
  let β : Fin n → ℝ × ℝ → ℝ := fun i p => if i = i₀ then squareBump s₀ t₀ r hr p else 0
  let G : Fin n → ℝ × ℝ × ℝ → TangentBundle I M :=
    fun i q => Φ i (q.2.1 - q.1 * β i q.2, q.2.2)
  have hβ : ∀ i, ContDiff ℝ ∞ (β i) := fun i => by
    by_cases h : i = i₀
    · simpa [β, h] using contDiff_squareBump (a := s₀) (b := t₀) hr
    · simpa [β, h] using contDiff_const
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I.tangent ∞ (G i) := fun i => by
    refine (hΦ.1 i).comp (ContDiff.contMDiff ?_)
    exact ((contDiff_fst.comp contDiff_snd).sub
      (contDiff_fst.mul ((hβ i).comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hβ1 : ∀ i p, |β i p| ≤ 1 := fun i p => by
    by_cases h : i = i₀
    · have := squareBump_mem_Icc (a := s₀) (b := t₀) hr p
      simp only [β, h, if_true]; exact abs_le.2 ⟨by linarith [this.1], this.2⟩
    · simp [β, h]
  have hβ0 : ∀ i p, β i p ≠ 0 → i = i₀ ∧ p ∈ periodicSquare s₀ t₀ (2 * r) := fun i p h => by
    by_cases hi : i = i₀
    · exact ⟨hi, tsupport_squareBump_subset hr (subset_tsupport _ (by simpa [β, hi] using h))⟩
    · simp [β, hi] at h
  have hout : ∀ c i s t, 2 * r < |s - s₀| → G i (c, s, t) = Φ i (s, t) := fun c i s t hs => by
    have : β i (s, t) = 0 := by_contra fun h => (hβ0 i _ h).2.1.not_gt hs
    simp [G, this]
  have hper : ∀ i c s, Periodic (fun t => G i (c, s, t)) 1 := fun i c s t => by
    have hb : β i (s, t + 1) = β i (s, t) := by
      by_cases h : i = i₀
      · simpa [β, h] using periodic_squareBump (a := s₀) (b := t₀) hr s t
      · simp [β, h]
    simp only [G, hb]
    exact (hΦ.2 _).periodic i t
  -- small delays give families of links with regular hits
  have hband : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ s ∈ Icc a b, IsFramedLinkBand fun i t => G i (c, s, t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have := eventually_isFramedLinkBand (θ₀ := ((0 : ℝ), s)) (U := univ)
      (G := fun i (q : (ℝ × ℝ) × ℝ) => G i (q.1.1, q.1.2, q.2)) isOpen_univ (fun i => ((hG i).comp
        (ContDiff.contMDiff ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))).contMDiffOn)
      (fun i θ _ => hper i θ.1 θ.2) trivial (by simpa [G] using hΦ.2 s)
    exact this
  have hregev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ q ∈ Icc a b ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ i j, IsRegularHit I (fun p => G i (c, p)) (k j) q := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun q hq => eventually_all.2 fun i =>
        eventually_all.2 fun j => ?_
    exact eventually_isRegularHit isOpen_univ (hG i).contMDiffOn (hk j) trivial
      (by simpa [G] using hreg i j q hq.1 hq.2.1 hq.2.2)
  obtain ⟨c, ⟨⟨hb, hq⟩, hcr⟩, hc⟩ := ((((hband.and hregev).and (eventually_lt_nhds hr)).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  have hc0 : 0 < c := hc
  have hmargin : ∀ i s t, β i (s, t) ≠ 0 → |s - s₀| ≤ 2 * r := fun i s t h => (hβ0 i _ h).2.1
  have hshift : ∀ i s t, s ∈ Icc a b → s - c * β i (s, t) ∈ Icc a b := fun i s t hs => by
    by_cases h : β i (s, t) = 0
    · simpa [h] using hs
    · obtain ⟨h1, h2⟩ := abs_le.1 (hmargin i s t h)
      have h' : |c * β i (s, t)| ≤ r := by
        rw [abs_mul, abs_of_pos hc0]
        exact (mul_le_of_le_one_right hc0.le (hβ1 _ _)).trans hcr.le
      obtain ⟨h3, h4⟩ := abs_le.1 h'
      constructor <;> linarith
  refine ⟨fun i p => G i (c, p), ⟨fun i => (hG i).comp (ContDiff.contMDiff
    (contDiff_const.prodMk contDiff_id)), fun s => ?_⟩, fun i t =>
      ⟨hout c i a t ?_, hout c i b t ?_⟩,
    fun i j q h1 h2 h3 => hq q ⟨h1, h2, h3⟩ i j, c, hc0, ?_⟩
  · by_cases hs : s ∈ Icc a b
    · exact hb s hs
    · have : 2 * r < |s - s₀| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h | h
        · rw [abs_of_neg (by linarith [hs₀.1])]; linarith
        · rw [abs_of_pos (by linarith [hs₀.2])]; linarith
      simpa [hout c _ s _ this] using hΦ.2 s
  · rw [abs_of_neg (sub_neg.2 hs₀.1)]; linarith
  · rw [abs_of_pos (sub_pos.2 hs₀.2)]; linarith
  -- the hits
  have hβt : ∀ x ∈ hits Φ k (Icc a b), ∀ s, β x.1 (s, x.2.2.2.1) ≠ 0 →
      x.1 = i₀ ∧ x.2.2.2.1 = t₀ := fun x hx s h => ⟨(hβ0 _ _ h).1,
    by_contra fun hne => (hβ0 _ _ h).2.2.not_gt (hsep x hx hne)⟩
  have hone : ∀ s, |s - s₀| ≤ r → β i₀ (s, t₀) = 1 := fun s hs => by
    simp [β, squareBump_eq_one hr (show (s, t₀) ∈ periodicSquare s₀ t₀ r from
      ⟨hs, by simp [hr.le]⟩)]
  ext ⟨i, j, s, t, u⟩
  constructor
  · rintro ⟨hs, ht, hu, e⟩
    have hx : (i, j, s - c * β i (s, t), t, u) ∈ hits Φ k (Icc a b) :=
      ⟨hshift i s t hs, ht, hu, e⟩
    have hsc : s - c * β i (s, t) = s₀ := hall _ hx
    refine ⟨_, hx, ?_⟩
    simp only
    by_cases hit : i = i₀ ∧ t = t₀
    · obtain ⟨rfl, rfl⟩ := hit
      have : |s - s₀| ≤ r := by
        rw [show s - s₀ = c * β i (s, t) by linarith, abs_mul, abs_of_pos hc0]
        exact (mul_le_of_le_one_right hc0.le (hβ1 _ _)).trans hcr.le
      rw [hone s this, mul_one] at hsc
      simp [show s₀ + c = s by linarith]
    · have : β i (s, t) = 0 := by_contra fun h => hit (hβt _ hx s h)
      rw [this, mul_zero, sub_zero] at hsc
      simp [hit, hsc]
  · rintro ⟨⟨i', j', s', t', u'⟩, hx, e⟩
    have hs' : s' = s₀ := hall _ hx
    obtain ⟨-, ht, hu, e'⟩ := hx
    subst hs'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    by_cases hit : i' = i₀ ∧ t' = t₀
    · obtain ⟨rfl, rfl⟩ := hit
      refine ⟨?_, ht, hu, ?_⟩
      · simp only [and_self, if_true]
        constructor <;> linarith [hs₀.1, hs₀.2]
      · simp only [and_self, if_true, G, hone (s' + c) (by simpa [abs_of_pos hc0] using hcr.le),
          mul_one, add_sub_cancel_right]
        exact e'
    · refine ⟨?_, ht, hu, ?_⟩
      · simp only [if_neg hit]; exact ⟨hs₀.1.le, hs₀.2.le⟩
      · have : β i' (s', t') = 0 :=
          by_contra fun h => hit (hβt _ ⟨Ioo_subset_Icc_self hs₀, ht, hu, e'⟩ s' h)
        simp only [if_neg hit, G, this, mul_zero, sub_zero]
        exact e'

end Canon.Skein
