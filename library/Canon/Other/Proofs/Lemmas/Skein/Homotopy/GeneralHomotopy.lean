import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SingleMeeting

/-!
# A general family does not change the class

The coincidences of a family in general position that happen at one time are separated by a small
push at one of their branches. So the class at both ends of a general family is the same.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- Coincidences of one time, of which one has a branch that another lacks, are separated by a
small push: there are no more of them, and if not fewer then two have different times. -/
lemma exists_separating_push (hE : finrank ℝ E = 3) {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hgen : ∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Φ (i, s, t))
    {x y : Fin n × Fin n × ℝ × ℝ × ℝ} (hx : x ∈ pairHits Φ (Icc a b))
    (hy : y ∈ pairHits Φ (Icc a b)) (hxs : x.2.2.1 = s₀) (hys : y.2.2.1 = s₀)
    (h1 : y.1 = x.1 → y.2.2.2.1 ≠ x.2.2.2.1) (h2 : y.2.1 = x.1 → y.2.2.2.2 ≠ x.2.2.2.1) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i)) ∧
      (∀ i s, Periodic (fun t => Ψ i (s, t)) 1) ∧
      (∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Ψ (i, s, t)) ∧
      (∀ i t, (Ψ i (a, t)).proj = (Φ i (a, t)).proj ∧ (Ψ i (b, t)).proj = (Φ i (b, t)).proj) ∧
      (pairHits Ψ (Icc a b)).ncard ≤ (pairHits Φ (Icc a b)).ncard ∧
      ((pairHits Ψ (Icc a b)).ncard = (pairHits Φ (Icc a b)).ncard →
        ∃ z ∈ pairHits Ψ (Icc a b), ∃ w ∈ pairHits Ψ (Icc a b), z.2.2.1 ≠ w.2.2.1) := by
  classical
  obtain ⟨i₀, j₀, s₁, t₀, u₀⟩ := x
  obtain rfl : s₁ = s₀ := hxs
  obtain ⟨hs, ht₀, -, -⟩ := id hx
  obtain ⟨W, hW⟩ := exists_pushWindow (I := I) (Φ i₀ (s₁, t₀)).proj
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((W.isOpen_dom.preimage ((FiberBundle.continuous_proj E _).comp (hΦ i₀).continuous)).mem_nhds
      (show (Φ i₀ (s₁, t₀)).proj ∈ W.dom from hW ▸ W.centre_mem_dom))
  have hne : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → t ≠ t₀ → Real.sin (Real.pi * (t - t₀)) ≠ 0 :=
    fun {t} ht hne h0 => by
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
      rw [mul_comm] at hm
      exact hne (eq_of_mem_Ico_of_sub_eq_int ht₀ ht (m := m)
        (by linarith [mul_left_cancel₀ Real.pi_ne_zero hm]))
  have hfar : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 2 * r ≤ 1 / 4 ∧ a < s₁ - 2 * r ∧ s₁ + 2 * r < b ∧
      2 * r < δ ∧ (y.1 = i₀ → 2 * r < |Real.sin (Real.pi * (y.2.2.2.1 - t₀))|) ∧
      (y.2.1 = i₀ → 2 * r < |Real.sin (Real.pi * (y.2.2.2.2 - t₀))|) := by
    have h : ∀ {c : ℝ}, 0 < c → ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * r < c := fun {c} hc =>
      eventually_nhdsWithin_of_eventually_nhds
        ((by fun_prop : Continuous fun r : ℝ => 2 * r).continuousAt.eventually_lt_const
          (by simpa using hc))
    have hA : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        y.1 = i₀ → 2 * r < |Real.sin (Real.pi * (y.2.2.2.1 - t₀))| := by
      by_cases hi : y.1 = i₀
      · exact (h (abs_pos.2 (hne hy.2.1 (h1 hi)))).mono fun r hr _ => hr
      · exact .of_forall fun r h' => absurd h' hi
    have hB : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        y.2.1 = i₀ → 2 * r < |Real.sin (Real.pi * (y.2.2.2.2 - t₀))| := by
      by_cases hi : y.2.1 = i₀
      · exact (h (abs_pos.2 (hne hy.2.2.1 (h2 hi)))).mono fun r hr _ => hr
      · exact .of_forall fun r h' => absurd h' hi
    filter_upwards [self_mem_nhdsWithin, h (show (0 : ℝ) < 1 / 4 by norm_num),
      h (sub_pos.2 hs₀.1), h (sub_pos.2 hs₀.2), h hδ, hA, hB] with r r0 r1 r2 r3 r4 r5 r6
    exact ⟨r0, r1.le, by linarith, by linarith, r4, r5, r6⟩
  obtain ⟨r, hr, hr4, hra, hrb, hrδ, hy₁, hy₂⟩ := hfar.exists
  set β : ℝ × ℝ → ℝ := squareBump s₁ t₀ r hr
  have hts := tsupport_squareBump_subset (a := s₁) (b := t₀) hr
  have hdom : ∀ p ∈ tsupport β, (Φ i₀ p).proj ∈ W.dom := fun p hp => by
    obtain ⟨k, hk⟩ := exists_int_dist_le (hts hp)
    have hp' : (Φ i₀ (p.1, p.2 - k)).proj ∈ W.dom :=
      hball (show (p.1, p.2 - k) ∈ Metric.ball (s₁, t₀) δ from hk.trans_lt hrδ)
    have e : Φ i₀ (p.1, p.2 - k) = Φ i₀ p := by
      simpa using (hper i₀ p.1).sub_int_mul_eq (x := p.2) k
    exact e ▸ hp'
  have hβ0 : ∀ p : ℝ × ℝ,
      2 * r < |p.1 - s₁| ∨ 2 * r < |Real.sin (Real.pi * (p.2 - t₀))| → β p = 0 := fun p hp => by
    by_contra h
    obtain ⟨e1, e2⟩ := hts (subset_closure h)
    exact hp.elim e1.not_gt e2.not_gt
  let G : Fin n → (ℝ × E × E) × ℝ × ℝ → TangentBundle I M := fun i q =>
    if i = i₀ then familyPush I W β t₀ (Φ i₀) q else Φ i q.2
  have hGsm : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × E × E) × ℝ × ℝ) I.tangent ∞ (G i)
      (pairParams W ×ˢ univ) := fun i => by
    by_cases h : i = i₀
    · simpa only [G, h, if_true] using contMDiffOn_familyPush (a := t₀)
        (squareBump_mem_Icc hr) hdom (hΦ i₀) (contDiff_squareBump hr)
    · simp only [G, h, if_false]
      exact ((hΦ i).comp contDiff_snd.contMDiff).contMDiffOn
  have hGper : ∀ i θ s, Periodic (fun t => G i (θ, s, t)) 1 := fun i θ s t => by
    have hB : β (s, t + 1) = β (s, t) := periodic_squareBump hr s t
    have hS : phaseSin t₀ (t + 1) = phaseSin t₀ t := by
      simp [phaseSin, show 2 * Real.pi * (t + 1 - t₀) =
        2 * Real.pi * (t - t₀) + 2 * Real.pi by ring]
    have hPer : ∀ i, Φ i (s, t + 1) = Φ i (s, t) := fun i => hper i s t
    by_cases h : i = i₀
    · simp only [G, h, if_true, familyPush, pushed, hB, hS, hPer]
    · simp only [G, h, if_false, hPer]
  have hG0 : (fun i p => G i ((0 : ℝ × E × E), p)) = Φ := by
    funext i p
    by_cases h : i = i₀
    · subst h; simp [G, familyPush_zero hdom]
    · simp [G, h]
  have hGout : ∀ i θ p, (i = i₀ → β p = 0) → G i (θ, p) = Φ i p := fun i θ p hp => by
    by_cases h : i = i₀
    · subst h; simp [G, familyPush, pushed, hp rfl]
    · simp [G, h]
  have hgen0 : ∀ i, ∀ s ∈ Icc a b, ∀ t,
      IsGeneralAt I (fun i p => G i ((0 : ℝ × E × E), p)) (i, s, t) := by
    rw [hG0]; exact hgen
  have hkeep : ∀ᶠ θ in 𝓝 (0 : ℝ × E × E), ∀ i, ∀ p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1,
      IsGeneralAt I (fun i p => G i (θ, p)) (i, p) :=
    eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun p hp => eventually_isGeneralAt
        (isOpen_pairParams W) hGsm (fun i θ _ => hGper i θ) (zero_mem_pairParams W)
        (hgen0 i p.1 hp.1 p.2)
  have hmap := eventually_exists_hit_map (isCompact_Icc (a := a) (b := b)) (isOpen_pairParams W)
    hGsm (fun i θ _ => hGper i θ) (zero_mem_pairParams W) hgen0 (show 0 < r / 4 by positivity)
  rw [hG0] at hmap
  obtain ⟨θ, ⟨hθgen, F, hF, hFinj, hFnear⟩, hθ, hnew⟩ :=
    exists_familyPush_core (a := t₀) hE hΦ (i₀ := i₀) (β := β) (contDiff_squareBump hr)
      (squareBump_mem_Icc hr) hdom hr4 (fun p hp => (hts (subset_closure hp)).2)
      (C := {p | |p.1 - s₁| < r ∧ |Real.sin (Real.pi * (p.2 - t₀))| < r})
      ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - s₁|) (g := fun _ => r) (by fun_prop)
        continuous_const).inter (isOpen_lt
        (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - t₀))|) (g := fun _ => r) (by fun_prop)
        continuous_const))
      (fun p hp => squareBump_eq_one hr ⟨hp.1.le, hp.2.le⟩) s₁ (inter_mem hkeep hmap)
  have hΨeq : update Φ i₀ (fun p => familyPush I W β t₀ (Φ i₀) (θ, p)) =
      fun i p => G i (θ, p) := by
    funext i p
    by_cases h : i = i₀
    · subst h; simp [G]
    · simp [G, h]
  rw [hΨeq] at hnew
  set Ψ : Fin n → ℝ × ℝ → TangentBundle I M := fun i p => G i (θ, p)
  have hΨ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i) := fun i =>
    (hGsm i).comp_contMDiff (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨hθ, trivial⟩
  have hΨper : ∀ i s, Periodic (fun t => Ψ i (s, t)) 1 := fun i s => hGper i θ s
  have hend : ∀ i (c t : ℝ), 2 * r < |c - s₁| → Ψ i (c, t) = Φ i (c, t) := fun i c t h =>
    hGout i θ _ fun _ => hβ0 _ (.inl h)
  have hgenΨ : ∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Ψ (i, s, t) := fun i s hs t => by
    have := (hθgen i (s, Int.fract t) ⟨hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      ).add_intCast hΨ hΨper ⌊t⌋
    rwa [Int.fract_add_floor] at this
  have hfin := finite_pairHits hΦ hper isCompact_Icc hgen
  refine ⟨Ψ, hΨ, hΨper, hgenΨ, fun i t => ⟨congrArg _ (hend i a t ?_), congrArg _ (hend i b t ?_)⟩,
    Set.ncard_le_ncard_of_injOn F hF hFinj hfin, fun heq => ?_⟩
  · rw [abs_sub_comm, abs_of_pos (by linarith [hs₀.1])]; linarith
  · rw [abs_of_pos (by linarith [hs₀.2])]; linarith
  have himage : F '' pairHits Ψ (Icc a b) = pairHits Φ (Icc a b) :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 hF)
      (by rw [hFinj.ncard_image, heq]) hfin
  obtain ⟨z, hz, hzx⟩ := himage.symm ▸ hx
  obtain ⟨e1, -, k, l, hzball⟩ := hFnear z hz
  rw [hzx] at e1 hzball
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hzball
  have hcore : |z.2.2.1 - s₁| < r ∧ |Real.sin (Real.pi * (z.2.2.2.1 - t₀))| < r := by
    refine ⟨by linarith [hzball.1], ?_⟩
    rw [show Real.pi * (z.2.2.2.1 - t₀) = Real.pi * (z.2.2.2.1 - k - t₀) + k * Real.pi by ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    refine Real.abs_sin_le_abs.trans_lt ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg (z.2.2.2.1 - k - t₀), hzball.2.1]
  have hzi : z.1 = i₀ := e1
  have hzne : z.2.2.1 ≠ s₁ := fun h => hz.2.2.2.2
    (((hnew (z.2.2.1, z.2.2.2.1) hcore).2 h).2 z.2.1 z.2.2.2.2 (by rw [← hzi]; exact hz.2.2.2.1)
      |>.imp_left (hzi.trans ·))
  have hy' : y ∈ pairHits Ψ (Icc a b) := by
    have e₁ : Ψ y.1 (y.2.2.1, y.2.2.2.1) = Φ y.1 (y.2.2.1, y.2.2.2.1) :=
      hGout y.1 θ (y.2.2.1, y.2.2.2.1) fun h => hβ0 _ (.inr (hy₁ h))
    have e₂ : Ψ y.2.1 (y.2.2.1, y.2.2.2.2) = Φ y.2.1 (y.2.2.1, y.2.2.2.2) :=
      hGout y.2.1 θ (y.2.2.1, y.2.2.2.2) fun h => hβ0 _ (.inr (hy₂ h))
    exact ⟨hy.1, hy.2.1, hy.2.2.1, by rw [e₁, e₂]; exact hy.2.2.2.1, hy.2.2.2.2⟩
  exact ⟨z, hz, y, hy', fun h => hzne (h.trans hys)⟩

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  (hfree : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → SkeinModule.mk o R A L = SkeinModule.mk o R A L')
  (hcross : ∀ {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {i₀ j₀ : Fin n} {s₀ t₀ u₀ ε r : ℝ},
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) →
    (∀ i s, Periodic (fun t => Φ i (s, t)) 1) → 0 < ε → 0 < r →
    (∀ i t, curveVelocity I (fun t => (Φ i (s₀, t)).proj) t ≠ 0) →
    (Φ i₀ (s₀, t₀)).proj = (Φ j₀ (s₀, u₀)).proj →
    (∀ s u, |s - s₀| ≤ ε → |u - u₀| < r → (Φ j₀ (s, u)).proj = (Φ j₀ (s₀, u)).proj) →
    IsRegularHit I (Φ i₀) (fun u => (Φ j₀ (s₀, u)).proj) (s₀, t₀, u₀) →
    (i₀ = j₀ → ∀ k : ℤ, u₀ ≠ t₀ + k) →
    (∀ i j s t u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = (Φ j (s, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (s = s₀ ∧
        ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
         (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))) →
    ∃ c, c ≠ 0 ∧ |c| ≤ ε ∧ ∀ L L' : FramedLink I M, IsMemberAt Φ (s₀ + c) L →
      IsMemberAt Φ (s₀ - c) L' → SkeinModule.mk o R A L = SkeinModule.mk o R A L')

include hfree hcross in
/-- A family in general position, embedded at two times, has the same class at both. -/
theorem mk_eq_of_general (hE : finrank ℝ E = 3) {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b : ℝ} (hab : a ≤ b)
    (hgen : ∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Φ (i, s, t)) {L L' : FramedLink I M}
    (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
  induction hN : (pairHits Φ (Icc a b)).ncard using Nat.strong_induction_on
    generalizing Φ a b L L' with
  | h N ih =>
  -- two coincidences at different times split the interval
  have split : ∀ {Ψ : Fin n → ℝ × ℝ → TangentBundle I M},
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i)) →
      (∀ i s, Periodic (fun t => Ψ i (s, t)) 1) →
      (∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Ψ (i, s, t)) →
      IsMemberAt Ψ a L → IsMemberAt Ψ b L' → (pairHits Ψ (Icc a b)).ncard ≤ N →
      ∀ x ∈ pairHits Ψ (Icc a b), ∀ y ∈ pairHits Ψ (Icc a b), x.2.2.1 < y.2.2.1 →
      SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
    intro Ψ hΨ hΨper hg ha hb hcard x hx y hy hxy
    have hfin := finite_pairHits hΨ hΨper isCompact_Icc hg
    obtain ⟨s, hs, hnot⟩ := ((Ioo_infinite hxy).sdiff (hfin.image fun z => z.2.2.1)).nonempty
    have has : a ≤ s := hx.1.1.trans hs.1.le
    have hsb : s ≤ b := hs.2.le.trans hy.1.2
    obtain ⟨K, hK⟩ := exists_isMemberAt hE hΨ hΨper fun i t =>
      isEmbeddedAt_of_forall_not_mem hΨper (S := Icc a b) ⟨has, hsb⟩
        (fun z hz e => hnot ⟨z, hz, e⟩) (hg i s ⟨has, hsb⟩ t).1
    have hlt : ∀ {c d : ℝ} {z : Fin n × Fin n × ℝ × ℝ × ℝ}, Icc c d ⊆ Icc a b →
        z ∈ pairHits Ψ (Icc a b) → z.2.2.1 ∉ Icc c d → (pairHits Ψ (Icc c d)).ncard < N :=
      fun hsub hz hz' => (Set.ncard_lt_ncard ((pairHits_mono hsub).ssubset_of_ne fun e =>
        hz' (e.symm ▸ hz).1) hfin).trans_le hcard
    exact (ih _ (hlt (Icc_subset_Icc le_rfl hsb) hy fun h => hs.2.not_ge h.2) hΨ hΨper has
        (fun i s' hs' => hg i s' ⟨hs'.1, hs'.2.trans hsb⟩) ha hK rfl).trans
      (ih _ (hlt (Icc_subset_Icc has le_rfl) hx fun h => hs.1.not_ge h.1) hΨ hΨper hsb
        (fun i s' hs' => hg i s' ⟨has.trans hs'.1, hs'.2⟩) hK hb rfl)
  by_cases h0 : pairHits Φ (Icc a b) = ∅
  · exact mk_eq_of_forall_isEmbeddedAt hfree hE hΦ hper (fun s hs i t =>
      isEmbeddedAt_of_forall_not_mem hper (S := Icc a b) (uIcc_of_le hab ▸ hs) (by simp [h0])
        (hgen i s (uIcc_of_le hab ▸ hs) t).1) hL hL'
  obtain ⟨⟨i₀, j₀, s₀, t₀, u₀⟩, hx⟩ := nonempty_iff_ne_empty.2 h0
  by_cases hall : ∀ z ∈ pairHits Φ (Icc a b), z.2.2.1 = s₀
  swap
  · push Not at hall
    obtain ⟨z, hz, hne⟩ := hall
    rcases hne.lt_or_gt with h | h
    exacts [split hΦ hper hgen hL hL' hN.le z hz _ hx h,
      split hΦ hper hgen hL hL' hN.le _ hx z hz h]
  have hs₀ : s₀ ∈ Ioo a b := by
    refine ⟨hx.1.1.lt_of_ne fun e => ?_, hx.1.2.lt_of_ne fun e => ?_⟩
    · exact not_mem_pairHits_of_isEmbeddedAt hL.isEmbeddedAt hx e.symm
    · exact not_mem_pairHits_of_isEmbeddedAt hL'.isEmbeddedAt hx e
  by_cases hsep : ∃ x ∈ pairHits Φ (Icc a b), ∃ y ∈ pairHits Φ (Icc a b),
      (y.1 = x.1 → y.2.2.2.1 ≠ x.2.2.2.1) ∧ (y.2.1 = x.1 → y.2.2.2.2 ≠ x.2.2.2.1)
  · -- several coincidences at one time
    obtain ⟨x, hx', y, hy, h1, h2⟩ := hsep
    obtain ⟨Ψ, hΨ, hΨper, hΨgen, hends, hle, htwo⟩ :=
      exists_separating_push hE hΦ hper hs₀ hgen hx' hy (hall x hx') (hall y hy) h1 h2
    have ha := hL.congr (Ψ := Ψ) fun i t => (hends i t).1
    have hb := hL'.congr (Ψ := Ψ) fun i t => (hends i t).2
    rcases hle.lt_or_eq with h | h
    · exact ih _ (hN ▸ h) hΨ hΨper hab hΨgen ha hb rfl
    obtain ⟨z, hz, w, hw, hne⟩ := htwo h
    rcases hne.lt_or_gt with h' | h'
    exacts [split hΨ hΨper hΨgen ha hb (hle.trans hN.le) z hz w hw h',
      split hΨ hΨper hΨgen ha hb (hle.trans hN.le) w hw z hz h']
  -- a single coincidence
  push Not at hsep
  have hswap : (j₀, i₀, s₀, u₀, t₀) ∈ pairHits Φ (Icc a b) :=
    ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2.swap⟩
  refine mk_eq_of_single_pair hfree hcross hE hΦ hper hs₀ hgen hx.2.2.2
    (fun i j s t u hs e => ?_) hL hL'
  have hmem := mem_pairHits_fract hper hs e
  refine ⟨hall _ hmem, ?_⟩
  have hfr : ∀ {t t' : ℝ}, t' = Int.fract t → ∃ k : ℤ, t = t' + k := fun {t t'} h =>
    ⟨⌊t⌋, by rw [h, Int.fract_add_floor]⟩
  have e1 : (i = i₀ ∧ t₀ = Int.fract t) ∨ (j = i₀ ∧ t₀ = Int.fract u) := by
    by_contra h
    push Not at h
    exact h.2 (hsep _ hx _ hmem fun hi he => h.1 hi he.symm).1
      (hsep _ hx _ hmem fun hi he => h.1 hi he.symm).2.symm
  have e2 : (i = j₀ ∧ u₀ = Int.fract t) ∨ (j = j₀ ∧ u₀ = Int.fract u) := by
    by_contra h
    push Not at h
    exact h.2 (hsep _ hswap _ hmem fun hi he => h.1 hi he.symm).1
      (hsep _ hswap _ hmem fun hi he => h.1 hi he.symm).2.symm
  have hdiff : i₀ = j₀ → t₀ ≠ u₀ := fun hij htu => hx.2.2.2.2 ⟨hij, 0, by simp [htu]⟩
  rcases e1 with ⟨hi, ht⟩ | ⟨hj, hu⟩
  · rcases e2 with ⟨hi', ht'⟩ | ⟨hj', hu'⟩
    · exact absurd (ht.trans ht'.symm) (hdiff (hi.symm.trans hi'))
    · exact .inl ⟨hi, hfr ht, hj', hfr hu'⟩
  · rcases e2 with ⟨hi', ht'⟩ | ⟨hj', hu'⟩
    · exact .inr ⟨hi', hfr ht', hj, hfr hu⟩
    · exact absurd (hu.trans hu'.symm) (hdiff (hj.symm.trans hj'))

end Canon.Skein
