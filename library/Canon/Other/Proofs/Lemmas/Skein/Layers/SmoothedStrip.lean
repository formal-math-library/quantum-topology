import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothedFamily

/-!
# Smoothing a homotopy of a piece of a closed curve

A homotopy, relative to the ends, of a piece of a smooth closed curve inside an open set is
replaced by a smooth family of closed curves which only moves a slightly larger piece, inside the
same open set.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The points of the strip `S × [a, b]` of parameters and their translates by the period. -/
def periodicStrip (S : Set ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S ∧ ∃ k : ℤ, p.2 - k ∈ Icc a b}

/-- A periodic family that is smooth off a strip has a smooth one that differs from it only in a
larger strip, where it keeps its values in a given open set. -/
theorem exists_smoothed_strip [FiniteDimensional ℝ E] (f : C(ℝ × ℝ, M))
    (hper : ∀ s, Periodic (fun t => f (s, t)) 1) {W : Set M} (hW : IsOpen W)
    {s₀ s₁ a b s₀' s₁' a' b' : ℝ} (h₀ : s₀' < s₀) (h₁ : s₁ < s₁') (ha : a' < a) (hb : b < b')
    (hmap : ∀ p ∈ Icc s₀' s₁' ×ˢ Icc a' b', f p ∈ W)
    (hsm : ∀ p, p ∉ periodicStrip (Icc s₀ s₁) a b → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s, Periodic (fun t => g (s, t)) 1) ∧
      (∀ p, p ∉ periodicStrip (Icc s₀' s₁') a' b' → g p = f p) ∧
      ∀ p ∈ Icc s₀' s₁' ×ˢ Icc a' b', g p ∈ W := by
  classical
  set B : Set (ℝ × ℝ) := Icc s₀' s₁' ×ˢ Icc a' b'
  set ε : ℝ := min (min (s₀ - s₀') (s₁' - s₁)) (min (min (a - a') (b' - b)) (1 / 4))
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min (by linarith) (by linarith)) (by norm_num))
  let K : Set (ℝ × ℝ) := Icc s₀ s₁ ×ˢ Icc a b
  have hspot : ∀ x : K, ∃ ρ r : ℝ, 0 < r ∧ 2 * r ≤ ε ∧
      Metric.ball (extChartAt I (f x.1) (f x.1)) ρ ∩ range I ⊆ (extChartAt I (f x.1)).target ∧
      ∀ p ∈ periodicSquare x.1.1 x.1.2 (2 * r), f p ∈ chartBall I (f x.1) ρ := by
    rintro ⟨⟨u, v⟩, -⟩
    obtain ⟨ρ, hρ, hball⟩ := exists_convex_chart_ball (I := I) (f (u, v))
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1
      (((isOpen_chartBall (I := I) (f (u, v)) ρ).preimage f.continuous).mem_nhds
        (show f (u, v) ∈ chartBall I (f (u, v)) ρ from
          ⟨mem_extChartAt_source _, Metric.mem_ball_self hρ⟩))
    refine ⟨ρ, min δ ε / 4, by positivity, by linarith [min_le_right δ ε], hball,
      fun p hp => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_dist_le hp
    have hp' := hδball (show (p.1, p.2 - k) ∈ Metric.ball (u, v) δ from
      hk.trans_lt (by linarith [min_le_left δ ε]))
    have e : f (p.1, p.2 - k) = f p := by simpa using (hper p.1).sub_int_mul_eq (x := p.2) k
    exact e ▸ hp'
  choose ρ r hr0 hr hball hval using hspot
  -- a point of a small square has a translate in the larger strip
  have hrep : ∀ (x : K), ∀ p ∈ periodicSquare x.1.1 x.1.2 (2 * r x), ∃ k : ℤ,
      (p.1, p.2 - k) ∈ B ∩ periodicSquare x.1.1 x.1.2 (2 * r x) := fun x p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := x.2
    obtain ⟨k, hk⟩ := exists_int_dist_le hp
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hk
    obtain ⟨k1, k2⟩ := abs_le.1 hk.1
    obtain ⟨k3, k4⟩ := abs_le.1 hk.2
    have hεl : ∀ x ∈ ({s₀ - s₀', s₁' - s₁, a - a', b' - b} : Set ℝ), ε ≤ x := by
      simp [ε]
    simp at hεl
    obtain ⟨e1, e2, e3, e4⟩ := hεl
    refine ⟨k, ⟨⟨by linarith [hr x], by linarith [hr x]⟩, by linarith [hr x],
      by linarith [hr x]⟩, hp.1, ?_⟩
    rw [show Real.pi * (p.2 - k - x.1.2) =
        Real.pi * (p.2 - x.1.2) - k * Real.pi by ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    exact hp.2
  obtain ⟨all, hall⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).elim_finite_subcover
    (fun x : K => {p | |p.1 - x.1.1| < r x ∧ |Real.sin (Real.pi * (p.2 - x.1.2))| < r x})
    (fun x => (isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - x.1.1|) (g := fun _ => r x) (by fun_prop)
      continuous_const).inter (isOpen_lt
        (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - x.1.2))|) (g := fun _ => r x)
        (by fun_prop) continuous_const))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, by simp [hr0], by simp [hr0]⟩
  let O : Set ((ℝ × ℝ) × M) := (⋂ x ∈ all,
    {y | y.1 ∉ periodicSquare x.1.1 x.1.2 (2 * r x) ∨ y.2 ∈ chartBall I (f x.1) (ρ x)}) ∩
      Prod.snd ⁻¹' W
  have hO : IsOpen O := (isOpen_biInter_finset fun x _ =>
    ((isClosed_periodicSquare _ _ _).isOpen_compl.preimage continuous_fst).union
      ((isOpen_chartBall _ _).preimage continuous_snd)).inter (hW.preimage continuous_snd)
  suffices key : ∀ part ⊆ all, ∃ g : ℝ × ℝ → M, Continuous g ∧
      (∀ s, Periodic (fun t => g (s, t)) 1) ∧
      (∀ p, p ∉ periodicStrip (Icc s₀' s₁') a' b' → g p = f p) ∧ (∀ p ∈ B, (p, g p) ∈ O) ∧
      (∀ p, p ∉ periodicStrip (Icc s₀ s₁) a b → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p) ∧
      ∀ x ∈ part, ∀ p : ℝ × ℝ, |p.1 - x.1.1| < r x →
        |Real.sin (Real.pi * (p.2 - x.1.2))| < r x → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p by
    obtain ⟨g, -, hgper, hgf, hgO, hg1, hg2⟩ := key all subset_rfl
    refine ⟨g, fun p => ?_, hgper, hgf, fun p hp => (hgO p hp).2⟩
    by_cases hp : p ∈ periodicStrip (Icc s₀ s₁) a b
    swap
    · exact hg1 p hp
    obtain ⟨h1, k, hk⟩ := hp
    obtain ⟨x, hx, hx1, hx2⟩ := mem_iUnion₂.1 (hall (show (p.1, p.2 - k) ∈ K from ⟨h1, hk⟩))
    refine hg2 x hx p hx1 ?_
    rw [show Real.pi * (p.2 - x.1.2) = Real.pi * (p.2 - k - x.1.2) + k * Real.pi by ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    exact hx2
  intro part
  induction part using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨f, f.continuous, hper, fun _ _ => rfl,
      fun p hp => ⟨mem_iInter₂.2 fun x _ => ?_, hmap p hp⟩, hsm, by simp⟩
    by_cases hp' : p ∈ periodicSquare x.1.1 x.1.2 (2 * r x)
    exacts [.inr (hval x p hp'), .inl hp']
  | insert x part _ ih =>
    intro hsub
    obtain ⟨hx, hpart⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨g, hg, hgper, hgf, hgO, hg1, hg2⟩ := ih hpart
    have hdom : ∀ p ∈ periodicSquare x.1.1 x.1.2 (2 * r x),
        g p ∈ chartBall I (f x.1) (ρ x) := fun p hp => by
      obtain ⟨k, hB', hp'⟩ := hrep x p hp
      have e : g (p.1, p.2 - k) = g p := by
        simpa using (hgper p.1).sub_int_mul_eq (x := p.2) k
      exact e ▸ (mem_iInter₂.1 (hgO _ hB').1 x hx).resolve_left (not_not.2 hp')
    obtain ⟨g', hg', hgper', hout, hgO', hkeep, hnew⟩ := exists_smoothing_step hg hgper
      (hr0 x) ((hr x).trans ((min_le_right _ _).trans (min_le_right _ _))) (hball x) hdom
      (isCompact_Icc.prod isCompact_Icc) hO hgO
    refine ⟨g', hg', hgper', fun p hp => (hout p fun hS => hp ?_).trans (hgf p hp), hgO',
      fun p hp => hkeep p (hg1 p hp), fun y hy p h1 h2 => ?_⟩
    · obtain ⟨k, hB', -⟩ := hrep x p hS
      exact ⟨hB'.1, k, hB'.2⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hnew p h1 h2
      · exact hkeep p (hg2 y hy p h1 h2)

/-- A continuous homotopy inside an open set, fixed at both ends, between a piece of a smooth
closed curve and a piece of another that agrees with it off that piece, gives a smooth family of
closed curves from the one to the other. It moves only a slightly larger piece, inside the same
open set. -/
theorem exists_smooth_pieceHomotopy [FiniteDimensional ℝ E] {P P' : ℝ → M}
    (hP : ContMDiff 𝓘(ℝ) I ∞ P) (hP' : ContMDiff 𝓘(ℝ) I ∞ P') (hPper : Periodic P 1)
    (hP'per : Periodic P' 1) {a b a' b' : ℝ} (ha : a' < a) (hab : a ≤ b) (hb : b < b')
    (hlen : b' - a' < 1) (heq : ∀ t ∈ Icc b (a + 1), P' t = P t) {W : Set M} (hW : IsOpen W)
    (hmargin : ∀ t ∈ Icc a' b', t ∉ Ioo a b → P t ∈ W) (G : ℝ × ℝ → M)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a b)) (hGW : ∀ p ∈ Icc 0 1 ×ˢ Icc a b, G p ∈ W)
    (hG0 : ∀ t ∈ Icc a b, G (0, t) = P t) (hG1 : ∀ t ∈ Icc a b, G (1, t) = P' t)
    (hGa : ∀ s ∈ Icc (0 : ℝ) 1, G (s, a) = P a) (hGb : ∀ s ∈ Icc (0 : ℝ) 1, G (s, b) = P b) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s, Periodic (fun t => g (s, t)) 1) ∧
      (∀ t, g (0, t) = P t) ∧ (∀ t, g (1, t) = P' t) ∧
      (∀ s t : ℝ, (∀ k : ℤ, t - k ∉ Icc a' b') → g (s, t) = P t) ∧
      ∀ p ∈ Icc 0 1 ×ˢ Icc a' b', g p ∈ W := by
  set σ : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one (3 * s - 1)
  have hσ : Continuous σ := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hσmem : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s => Subtype.prop _
  let F : ℝ × ℝ → M := fun p => if p.2 ≤ b then G (σ p.1, p.2) else P p.2
  have hper' : ∀ u : ℝ, ∀ k : ℤ, P (u - k) = P u := fun u k => by
    simpa using hPper.sub_int_mul_eq (x := u) k
  have hper'' : ∀ u : ℝ, ∀ k : ℤ, P' (u - k) = P' u := fun u k => by
    simpa using hP'per.sub_int_mul_eq (x := u) k
  -- the representative of a parameter in `[a, a + 1)`
  let rep : ℝ → ℝ := fun t => a + Int.fract (t - a)
  have hrep : ∀ t, rep t ∈ Ico a (a + 1) := fun t =>
    ⟨by simp [rep], by simp [rep, Int.fract_lt_one]⟩
  have hrepk : ∀ t, rep t = t - ⌊t - a⌋ := fun t => by simp only [rep, Int.fract]; ring
  let f : ℝ × ℝ → M := fun p => F (p.1, rep p.2)
  have hf : Continuous f := by
    have hc : ContinuousOn (Function.uncurry fun s u => F (s, a + u)) (univ ×ˢ Icc (0 : ℝ) 1) := by
      apply ContinuousOn.if
      · rintro ⟨s, u⟩ ⟨⟨-, -⟩, hu⟩
        have : a + u = b := frontier_le_subset_eq (f := fun p : ℝ × ℝ => a + p.2)
          (g := fun _ => b) (by fun_prop) continuous_const hu
        simp only
        rw [this, hGb _ (hσmem s)]
      · refine hG.comp ((hσ.comp continuous_fst).prodMk
          (continuous_const.add continuous_snd)).continuousOn ?_
        rintro ⟨s, u⟩ ⟨⟨-, hu⟩, hcl⟩
        refine ⟨hσmem s, by dsimp only; linarith [hu.1], ?_⟩
        exact closure_minimal (fun q hq => hq) (isClosed_le (f := fun p : ℝ × ℝ => a + p.2)
          (g := fun _ => b) (by fun_prop) continuous_const) hcl
      · exact ((hP.continuous.comp (continuous_const.add continuous_snd))).continuousOn
    have h := (hc.comp_fract' fun s => ?_).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const) :
        Continuous fun p : ℝ × ℝ => (p.1, p.2 - a))
    · exact h
    · simp only [F]
      rw [if_pos (by linarith : a + 0 ≤ b), add_zero, hGa _ (hσmem s), if_neg (by linarith)]
      exact (hPper a).symm
  -- outside the middle third of times and off the piece the family is smooth
  have hpiece : ∀ s t, b < rep t → f (s, t) = P t := fun s t h => by
    show F (s, rep t) = P t
    simp only [F]
    rw [if_neg (not_le.2 h), hrepk, hper']
  have hlow : ∀ s ≤ 1 / 3, ∀ t, f (s, t) = P t := fun s hs t => by
    by_cases h : b < rep t
    · exact hpiece s t h
    · have e : σ s = 0 := by simp [σ, projIcc_of_le_left _ (show 3 * s - 1 ≤ 0 by linarith)]
      show F (s, rep t) = P t
      simp only [F]
      rw [if_pos (not_lt.1 h), e, hG0 _ ⟨(hrep t).1, not_lt.1 h⟩, hrepk, hper']
  have hhigh : ∀ s, 2 / 3 ≤ s → ∀ t, f (s, t) = P' t := fun s hs t => by
    by_cases h : b < rep t
    · rw [hpiece s t h, ← hper' t ⌊t - a⌋, ← hper'' t ⌊t - a⌋, ← hrepk,
        heq _ ⟨h.le, (hrep t).2.le⟩]
    · have e : σ s = 1 := by simp [σ, projIcc_of_right_le _ (show 1 ≤ 3 * s - 1 by linarith)]
      show F (s, rep t) = P' t
      simp only [F]
      rw [if_pos (not_lt.1 h), e, hG1 _ ⟨(hrep t).1, not_lt.1 h⟩, hrepk, hper'']
  have hout : ∀ s t : ℝ, (∀ k : ℤ, t - (k : ℝ) ∉ Icc a b) → f (s, t) = P t := fun s t h =>
    hpiece s t (not_le.1 fun hle => h ⌊t - a⌋ (by rw [← hrepk]; exact ⟨(hrep t).1, hle⟩))
  have hfper : ∀ s, Periodic (fun t => f (s, t)) 1 := fun s t => by
    simp [f, rep, add_sub_right_comm]
  have hfW : ∀ p ∈ Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc a' b', f p ∈ W := fun p hp => by
    show F (p.1, rep p.2) ∈ W
    by_cases h : rep p.2 ≤ b
    · simp only [F, if_pos h]
      exact hGW _ ⟨hσmem _, (hrep _).1, h⟩
    · simp only [F]
      rw [if_neg h, hrepk, hper']
      refine hmargin _ hp.2 fun hio => h ?_
      rw [show rep p.2 = p.2 by simp [rep, Int.fract_eq_self.2 ⟨sub_nonneg.2 hio.1.le,
        by linarith [hio.2]⟩]]
      exact hio.2.le
  have hfs : ∀ p : ℝ × ℝ, p ∉ periodicStrip (Icc (1 / 4) (3 / 4)) a b →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p := fun p hp => by
    rcases not_and_or.1 hp with h | h
    · rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · refine ((hP.comp contDiff_snd.contMDiff ) p).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with q hq
        exact hlow _ (by linarith) _
      · refine ((hP'.comp contDiff_snd.contMDiff ) p).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with q hq
        exact hhigh _ (by linarith) _
    · refine ((hP.comp contDiff_snd.contMDiff ) p).congr_of_eventuallyEq ?_
      have hlt : b < rep p.2 := not_le.1 fun hle => h ⟨⌊p.2 - a⌋, by
        rw [← hrepk]; exact ⟨(hrep _).1, hle⟩⟩
      filter_upwards [(isOpen_Ioo.preimage (continuous_snd.sub continuous_const)).mem_nhds
        (show p.2 - ⌊p.2 - a⌋ ∈ Ioo b (a + 1) from by rw [← hrepk]; exact ⟨hlt, (hrep _).2⟩)]
        with q hq
      refine hout _ _ fun k hk => ?_
      simp only [mem_preimage, Pi.sub_apply, mem_Ioo] at hq
      have h1 : ((⌊p.2 - a⌋ : ℤ) : ℝ) < k := by linarith [hq.1, hk.2]
      have h2 : (k : ℝ) < ((⌊p.2 - a⌋ : ℤ) : ℝ) + 1 := by linarith [hq.2, hk.1]
      norm_cast at h1 h2
      omega
  obtain ⟨g, hgs, hgper, hgf, hgW⟩ := exists_smoothed_strip (I := I) ⟨f, hf⟩ hfper hW
    (s₀ := 1 / 4) (s₁ := 3 / 4) (s₀' := 1 / 8) (s₁' := 7 / 8) (by norm_num) (by norm_num) ha hb
    hfW hfs
  refine ⟨g, hgs, hgper, fun t => ?_, fun t => ?_, fun s t ht => ?_, fun p hp => ?_⟩
  · rw [hgf _ fun h => by linarith [h.1.1]]
    exact hlow 0 (by norm_num) t
  · rw [hgf _ fun h => by linarith [h.1.2]]
    exact hhigh 1 (by norm_num) t
  · rw [hgf _ fun h => ht _ h.2.choose_spec]
    exact hout s t fun k hk => ht k ⟨by linarith [hk.1], by linarith [hk.2]⟩
  · by_cases h : p.1 ∈ Icc (1 / 8 : ℝ) (7 / 8)
    · exact hgW p ⟨h, hp.2⟩
    · rw [hgf p fun h' => h h'.1]
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      have hPW : ∀ t ∈ Icc a' b', P t ∈ W := fun t ht => by
        by_cases hio : t ∈ Ioo a b
        · rw [← hG0 t (Ioo_subset_Icc_self hio)]
          exact hGW _ ⟨left_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self hio⟩
        · exact hmargin t ht hio
      rcases h with h | h
      · show f (p.1, p.2) ∈ W
        rw [hlow _ (by linarith)]
        exact hPW _ hp.2
      · show f (p.1, p.2) ∈ W
        rw [hhigh _ (by linarith)]
        by_cases hio : p.2 ∈ Icc a b
        · rw [← hG1 _ hio]; exact hGW _ ⟨right_mem_Icc.2 zero_le_one, hio⟩
        · rw [← hper'' p.2 ⌊p.2 - a⌋, ← hrepk, heq _ ⟨?_, (hrep _).2.le⟩, hrepk, hper']
          · exact hmargin _ hp.2 fun hio' => hio (Ioo_subset_Icc_self hio')
          · rw [mem_Icc, not_and_or, not_le, not_le] at hio
            rcases hio with hio | hio
            · have : ⌊p.2 - a⌋ = -1 := Int.floor_eq_iff.2
                ⟨by push_cast; linarith [hp.2.1], by push_cast; linarith⟩
              rw [hrepk, this]; push_cast; linarith [hp.2.1]
            · have : ⌊p.2 - a⌋ = 0 := Int.floor_eq_iff.2
                ⟨by push_cast; linarith, by push_cast; linarith [hp.2.2]⟩
              rw [hrepk, this]; push_cast; linarith

end Canon.Skein
