/-
Arcs in the plane straightened piece by piece inside thin diamonds.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.DiamondBend
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Straightening plane arcs inside diamonds

Regular arcs of class `C¹` in the plane that meet only at their ends, there in distinct
directions, are cut into short pieces.  Each piece differs little from its chord, and this
difference, bent over the diamond about the chord, is a contraction.  Diamonds of two pieces meet
only in common ends, so one homeomorphism of the plane carries every piece onto its chord,
affinely in the parameter, and its inverse is of class `C¹` on the halves of the diamonds.

## Main results

* `TuraevViro.Surfaces.exists_lens_straightening`: the straightening homeomorphism.
-/

open Function Set Filter
open scoped Topology NNReal

noncomputable section

namespace TuraevViro.Surfaces

variable {k : ℕ} {g : Fin k → ℝ → ℂ}

/-- Short secants of regular arcs are close to the velocity at their first end. -/
theorem exists_forall_secant_le (hg : ∀ i, ContDiff ℝ 1 (g i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s - a| ≤ η → |t - a| ≤ η → ‖g i t - g i s - (t - s) • deriv (g i) a‖ ≤ ε * |t - s| := by
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      |u - a| ≤ η → ‖deriv (g i) u - deriv (g i) a‖ ≤ ε := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff_le.1
      (isCompact_Icc.uniformContinuousOn_of_continuous
        ((hg i).continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)) ε hε
    filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' a ha u hu hua
    have := h u hu a ha ((Real.dist_eq u a).trans_le (hua.trans hη'.2.le))
    rwa [dist_eq_norm] at this
  obtain ⟨η, hη, hη0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun i a ha s hs t ht hsa hta => ?_⟩
  have hd : ∀ u, HasDerivAt (fun u => g i u - u • deriv (g i) a)
      (deriv (g i) u - deriv (g i) a) u := fun u => by
    simpa using (((hg i).differentiable one_ne_zero) u).hasDerivAt.fun_sub
      ((hasDerivAt_id u).smul_const (deriv (g i) a))
  have := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) (C := ε) (fun u hu => hη i a ha u
      (uIcc_subset_Icc hs ht hu) ?_) left_mem_uIcc right_mem_uIcc
  · rw [Real.norm_eq_abs] at this
    rwa [show g i t - t • deriv (g i) a - (g i s - s • deriv (g i) a) =
      g i t - g i s - (t - s) • deriv (g i) a by rw [sub_smul]; abel] at this
  · rcases le_total s t with h | h
    · rw [uIcc_of_le h] at hu
      exact abs_le.2 ⟨by linarith [(abs_le.1 hsa).1, hu.1], by linarith [(abs_le.1 hta).2, hu.2]⟩
    · rw [uIcc_of_ge h] at hu
      exact abs_le.2 ⟨by linarith [(abs_le.1 hta).1, hu.1], by linarith [(abs_le.1 hsa).2, hu.2]⟩

/-- **Two points of arcs are as far apart as they are along the arcs**, when the arcs are regular
and meet only at ends, in distinct directions. -/
theorem exists_forall_dist_ge (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (g i) t ≠ 0)
    (hmeet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g i s = g j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (g i) s ≠ r • ((1 - 2 * t) • deriv (g j) t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ ‖g i s - g j t‖ ∨ (i = j ∧ c * |s - t| ≤ ‖g i s - g j t‖) ∨
        ∃ e e' : ℝ, (e = 0 ∨ e = 1) ∧ (e' = 0 ∨ e' = 1) ∧
          c * (|s - e| + |t - e'|) ≤ ‖g i s - g j t‖ := by
  suffices h : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      c ≤ ‖g i p.1 - g j p.2‖ ∨ (i = j ∧ c * |p.1 - p.2| ≤ ‖g i p.1 - g j p.2‖) ∨
        ∃ e e' : ℝ, (e = 0 ∨ e = 1) ∧ (e' = 0 ∨ e' = 1) ∧
          c * (|p.1 - e| + |p.2 - e'|) ≤ ‖g i p.1 - g j p.2‖ by
    obtain ⟨c, hc, hc0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨c, hc0, fun i j s hs t ht => hc i j (s, t) ⟨hs, ht⟩⟩
  refine eventually_all.2 fun i => eventually_all.2 fun j =>
    (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun K => ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p ∈ K,
        c ≤ ‖g i p.1 - g j p.2‖ ∨ (i = j ∧ c * |p.1 - p.2| ≤ ‖g i p.1 - g j p.2‖) ∨
          ∃ e e' : ℝ, (e = 0 ∨ e = 1) ∧ (e' = 0 ∨ e' = 1) ∧
            c * (|p.1 - e| + |p.2 - e'|) ≤ ‖g i p.1 - g j p.2‖)
      (Eventually.of_forall fun _ p hp => hp.elim) (fun K L hKL h => h.mono fun c hc p hp =>
        hc p (hKL hp))
      (fun K L hK hL => (hK.and hL).mono fun c hc p hp => hp.elim (hc.1 p) (hc.2 p)) ?_
  rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
  have hcont : Continuous fun p : ℝ × ℝ => ‖g i p.1 - g j p.2‖ :=
    (((hg i).continuous.comp continuous_fst).sub ((hg j).continuous.comp continuous_snd)).norm
  have hstrict : ∀ (l : Fin k) (u : ℝ), ∀ ε > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (u, u),
      ‖g l p.1 - g l p.2 - (p.1 - p.2) • deriv (g l) u‖ ≤ ε * |p.1 - p.2| := fun l u ε hε => by
    have h := (hasStrictFDerivAt_iff_isLittleO.1
      (HasStrictDerivAt.hasStrictFDerivAt
        ((hg l).contDiffAt.hasStrictDerivAt one_ne_zero (x := u)))).def hε
    simpa [Real.norm_eq_abs] using h
  by_cases heq : g i s₀ = g j t₀
  swap
  · have hpos : 0 < ‖g i s₀ - g j t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
    refine ⟨{p | ‖g i s₀ - g j t₀‖ / 2 ≤ ‖g i p.1 - g j p.2‖}, mem_nhdsWithin_of_mem_nhds
      ((hcont.tendsto (s₀, t₀)).eventually_const_le (half_lt_self hpos)), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with c hc p hp
    exact Or.inl (hc.2.le.trans hp)
  by_cases hsame : (i, s₀) = (j, t₀)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsame
    have hv : 0 < ‖deriv (g i) s₀‖ := norm_pos_iff.2 (hd i s₀ hs₀)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hstrict i s₀ _ (half_pos hv)), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos hv)] with c hc p hp
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    have h := (norm_le_norm_add_norm_sub' ((p.1 - p.2) • deriv (g i) s₀)
      (g i p.1 - g i p.2)).trans (add_le_add le_rfl ((norm_sub_rev _ _).trans_le hp))
    rw [norm_smul, Real.norm_eq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_right hc.2.le (abs_nonneg (p.1 - p.2))]
  -- two ends in one point
  obtain ⟨hs, ht, hdir⟩ := hmeet i j s₀ hs₀ t₀ ht₀ heq hsame
  have hunit : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      s - e = |s - e| * (1 - 2 * e) ∧ |1 - 2 * e| = 1 := by
    rintro e (rfl | rfl) s hs'
    · simp [abs_of_nonneg hs'.1]
    · rw [abs_of_nonpos (by linarith [hs'.2])]
      constructor <;> norm_num
  set A := (1 - 2 * s₀) • deriv (g i) s₀ with hA
  set B := (1 - 2 * t₀) • deriv (g j) t₀ with hB
  have hnz : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l, ∀ h : e ∈ Icc (0 : ℝ) 1,
      (1 - 2 * e) • deriv (g l) e ≠ 0 := fun e he l h =>
    smul_ne_zero (fun h0 => by simpa [h0] using (hunit e he e h).2) (hd l e h)
  have hA0 : A ≠ 0 := hnz s₀ hs i hs₀
  have hB0 : B ≠ 0 := hnz t₀ ht j ht₀
  -- the two directions are apart
  obtain ⟨q₀, hq₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (f := fun q : ℝ => ‖q • A - (1 - q) • B‖) (by fun_prop)
  set c₀ := ‖q₀ • A - (1 - q₀) • B‖
  have hc₀ : 0 < c₀ := norm_pos_iff.2 fun h => by
    rw [sub_eq_zero] at h
    rcases hq₀.1.eq_or_lt with h0 | h0
    · simp [← h0] at h
      exact hB0 h.symm
    rcases hq₀.2.eq_or_lt with h1 | h1
    · simp [h1] at h
      exact hA0 h
    refine hdir ((1 - q₀) / q₀) (div_pos (sub_pos.2 h1) h0) ?_
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  have hcone : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → c₀ * (p + q) ≤ ‖p • A - q • B‖ := fun p q hp hq => by
    rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    have hle : c₀ ≤ ‖(p / (p + q)) • A - (1 - p / (p + q)) • B‖ := hmin ⟨by positivity,
      div_le_one_of_le₀ (by linarith) h0.le⟩
    have e : p • A - q • B = (p + q) • ((p / (p + q)) • A - (1 - p / (p + q)) • B) := by
      rw [smul_sub, smul_smul (p + q) _ A, smul_smul (p + q) _ B, mul_div_cancel₀ _ h0.ne', mul_sub,
        mul_one, mul_div_cancel₀ _ h0.ne', add_sub_cancel_left]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos h0, mul_comm]
    exact mul_le_mul_of_nonneg_left hle h0.le
  have h₁ := ((continuous_fst.prodMk (continuous_const (y := s₀))).tendsto
    ((s₀, t₀) : ℝ × ℝ)).eventually (hstrict i s₀ (c₀ / 2) (half_pos hc₀))
  have h₂ := ((continuous_snd.prodMk (continuous_const (y := t₀))).tendsto
    ((s₀, t₀) : ℝ × ℝ)).eventually (hstrict j t₀ (c₀ / 2) (half_pos hc₀))
  refine ⟨_, inter_mem_nhdsWithin _ (h₁.and h₂), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hc₀)] with c hc p hp
  obtain ⟨⟨hp1, hp2⟩, e1, e2⟩ := hp
  refine Or.inr (Or.inr ⟨s₀, t₀, hs, ht, ?_⟩)
  have r1 : (p.1 - s₀) • deriv (g i) s₀ = |p.1 - s₀| • A := by
    rw [hA, smul_smul, ← (hunit s₀ hs p.1 hp1).1]
  have r2 : (p.2 - t₀) • deriv (g j) t₀ = |p.2 - t₀| • B := by
    rw [hB, smul_smul, ← (hunit t₀ ht p.2 hp2).1]
  rw [r1] at e1
  rw [r2] at e2
  have h3 := hcone _ _ (abs_nonneg (p.1 - s₀)) (abs_nonneg (p.2 - t₀))
  have e : |p.1 - s₀| • A - |p.2 - t₀| • B = (g i p.1 - g j p.2) -
      ((g i p.1 - g i s₀ - |p.1 - s₀| • A) - (g j p.2 - g j t₀ - |p.2 - t₀| • B)) := by
    rw [heq]
    abel
  rw [e] at h3
  have h4 := h3.trans ((norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
    (add_le_add e1 e2))))
  nlinarith [mul_le_mul_of_nonneg_right hc.2.le
    (add_nonneg (abs_nonneg (p.1 - s₀)) (abs_nonneg (p.2 - t₀)))]

/-- **Straightening of arcs on pieces.**  Regular arcs of class `C¹` that meet only at their
ends, there in distinct directions, are cut into `N` equal pieces, for `N` large enough, and a
homeomorphism of the plane carries every piece onto its chord, affinely in the parameter.  Its
inverse expands no distance by less than one half, is of class `C¹` on the halves of thin
diamonds about the chords and fixes the points outside them; two diamonds meet only in common
ends. -/
theorem exists_lens_straightening (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (g i) t ≠ 0)
    (hmeet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g i s = g j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (g i) s ≠ r • ((1 - 2 * t) • deriv (g j) t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ h : ℂ ≃ₜ ℂ,
      (∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → h z = z) ∧ AntilipschitzWith 2 h.symm ∧
      (∀ (i : Fin k) (a : ℕ), a < N → g i (a / N) ≠ g i ((a + 1 : ℕ) / N) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, h.symm ((1 - s) • g i (a / N) + s • g i ((a + 1 : ℕ) / N)) =
          g i ((a + s) / N)) ∧
      (∀ (i : Fin k) (a : ℕ) (b : Bool), a < N → ContDiffOn ℝ 1 h.symm
        (halfDiamond (g i (a / N)) (g i ((a + 1 : ℕ) / N)) δ b)) ∧
      (∀ z, (∀ (i : Fin k) (a : ℕ), a < N →
          z ∉ openDiamond (g i (a / N)) (g i ((a + 1 : ℕ) / N)) δ) → h.symm z = z) ∧
      ∀ (i j : Fin k) (a b : ℕ), a < N → b < N → (i, a) ≠ (j, b) → ∀ c c' : Bool,
        halfDiamond (g i (a / N)) (g i ((a + 1 : ℕ) / N)) δ c ∩
            halfDiamond (g j (b / N)) (g j ((b + 1 : ℕ) / N)) δ c' ⊆
          {g i (a / N), g i ((a + 1 : ℕ) / N)} ∩ {g j (b / N), g j ((b + 1 : ℕ) / N)} := by
  classical
  set S := ⋃ i, deriv (g i) '' Icc (0 : ℝ) 1
  have hSc : IsCompact S :=
    isCompact_iUnion fun i => isCompact_Icc.image ((hg i).continuous_deriv le_rfl)
  obtain ⟨μ, hμ, hμS⟩ := Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl 0
    (show (0 : ℂ) ∈ Sᶜ from fun h => by
      obtain ⟨i, t, ht, h0⟩ := mem_iUnion.1 h
      exact hd i t ht h0)
  obtain ⟨M, hM0, hM⟩ := hSc.isBounded.exists_pos_norm_le
  obtain ⟨c, hc, hdist⟩ := exists_forall_dist_ge hg hd hmeet
  set δ := min 1 (c / (9 * M))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : 9 * M * δ ≤ c := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (c / (9 * M)) : δ ≤ _)
    linarith
  set ε := min M (μ * δ / 128)
  obtain ⟨η, hη, hsec⟩ := exists_forall_secant_le hg (show 0 < ε by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt η⁻¹
  refine ⟨δ, hδ, N₀ + 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) / N ≤ η := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hη (hN₀.le.trans (Nat.cast_le.2 (by omega)))
  -- one piece
  set u : Fin N → ℝ → ℝ := fun a x => ((a : ℝ) + x) / N with hu
  have hu0 : ∀ a, u a 0 = (a : ℝ) / N := fun a => by simp [u]
  have hu1 : ∀ a, u a 1 = ((a.1 + 1 : ℕ) : ℝ) / N := fun a => by simp [u]
  have humem : ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, u a x ∈ Icc (0 : ℝ) 1 := fun a x hx => by
    have ha : (a : ℝ) + 1 ≤ N := by exact_mod_cast a.2
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) hN0.le,
      (div_le_one hN0).2 (by linarith [hx.2])⟩
  have hsec' : ∀ i a, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖g i (u a y) - g i (u a x) - ((y - x) / N) • deriv (g i) (u a 0)‖ ≤ ε * |y - x| / N := by
    intro i a x hx y hy
    have hn : ∀ z ∈ Icc (0 : ℝ) 1, |u a z - u a 0| ≤ η := fun z hz => by
      rw [hu, ← sub_div, add_sub_add_left_eq_sub, sub_zero, abs_of_nonneg (by have := hz.1; positivity)]
      exact le_trans (div_le_div_of_nonneg_right hz.2 hN0.le) hN1
    have := hsec i _ (humem a 0 (left_mem_Icc.2 zero_le_one)) _ (humem a x hx) _ (humem a y hy)
      (hn x hx) (hn y hy)
    simp only [hu, ← sub_div, add_sub_add_left_eq_sub] at this
    rwa [abs_div, abs_of_pos hN0, ← mul_div_assoc] at this
  let P : Fin k × Fin N → ℂ := fun p => g p.1 (u p.2 0)
  let Q : Fin k × Fin N → ℂ := fun p => g p.1 (u p.2 1)
  have hlen : ∀ p, μ / (2 * N) ≤ ‖Q p - P p‖ ∧ ‖Q p - P p‖ ≤ 2 * M / N := fun p => by
    have h := hsec' p.1 p.2 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    have hv : deriv (g p.1) (u p.2 0) ∈ S :=
      mem_iUnion.2 ⟨p.1, _, humem _ _ (left_mem_Icc.2 zero_le_one), rfl⟩
    have hv1 := hM _ hv
    have hv0 : μ ≤ ‖deriv (g p.1) (u p.2 0)‖ := by
      by_contra h0
      exact hμS (mem_ball_zero_iff.2 (not_le.1 h0)) hv
    have hε1 : ε ≤ μ / 2 := (min_le_right _ _).trans (by
      have := mul_le_mul_of_nonneg_left hδ1 hμ.le; linarith)
    have hε2 : ε ≤ M := min_le_left _ _
    have hnorm : ‖((1 - (0 : ℝ)) / N) • deriv (g p.1) (u p.2 0)‖ =
        ‖deriv (g p.1) (u p.2 0)‖ / N := by
      rw [norm_smul, sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    have ha := norm_le_norm_add_norm_sub' (((1 - (0 : ℝ)) / N) • deriv (g p.1) (u p.2 0))
      (Q p - P p)
    have hb := norm_le_norm_add_norm_sub' (Q p - P p)
      (((1 - (0 : ℝ)) / N) • deriv (g p.1) (u p.2 0))
    rw [norm_sub_rev (((1 - (0 : ℝ)) / N) • deriv (g p.1) (u p.2 0))] at ha
    rw [hnorm] at ha hb
    rw [sub_zero, abs_one, mul_one] at h
    have e : μ / (2 * N) = μ / 2 / N := by ring
    constructor
    · have h₁ := div_le_div_of_nonneg_right hv0 hN0.le
      have h₂ := div_le_div_of_nonneg_right hε1 hN0.le
      have h₃ : μ / N - μ / 2 / N = μ / 2 / N := by ring
      linarith [show ‖Q p - P p - ((1 - (0 : ℝ)) / N) • deriv (g p.1) (u p.2 0)‖ ≤ ε / N from by
        simpa using h]
    · have h₁ := div_le_div_of_nonneg_right hv1 hN0.le
      have h₂ := div_le_div_of_nonneg_right hε2 hN0.le
      have h₃ : M / N + M / N = 2 * M / N := by ring
      linarith [show ‖Q p - P p - ((1 - (0 : ℝ)) / N) • deriv (g p.1) (u p.2 0)‖ ≤ ε / N from by
        simpa using h]
  have hPQ : ∀ p, P p ≠ Q p := fun p h => by
    have := (hlen p).1
    rw [h, sub_self, norm_zero] at this
    exact this.not_gt (by positivity)
  have hflat : ∀ p, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      ‖g p.1 (u p.2 y) - g p.1 (u p.2 x) - ((y - x : ℝ) : ℂ) * (Q p - P p)‖ ≤
        δ / 32 * (y - x) * ‖Q p - P p‖ := fun p x hx y hy hxy => by
    set v := deriv (g p.1) (u p.2 0)
    have h := hsec' p.1 p.2 x hx y hy
    have h' := hsec' p.1 p.2 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h
    rw [sub_zero, abs_one, mul_one] at h'
    have e : g p.1 (u p.2 y) - g p.1 (u p.2 x) - ((y - x : ℝ) : ℂ) * (Q p - P p) =
        (g p.1 (u p.2 y) - g p.1 (u p.2 x) - ((y - x) / N) • v) -
          (y - x) • (g p.1 (u p.2 1) - g p.1 (u p.2 0) - (1 / (N : ℝ)) • v) := by
      rw [← Complex.real_smul, smul_sub, smul_sub, smul_smul, mul_one_div]
      simp only [P, Q, smul_sub]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)]
    have hε1 : ε * 128 ≤ μ * δ := by
      have := min_le_right M (μ * δ / 128)
      show min _ _ * 128 ≤ _
      linarith
    have h₁ := mul_le_mul_of_nonneg_left (hlen p).1 hδ.le
    have h₂ : ε / N * 64 ≤ δ * (μ / (2 * N)) := by
      rw [show δ * (μ / (2 * N)) = μ * δ / 2 / N by ring, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hN0.le
    have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) (sub_nonneg.2 hxy)
    have h₄ : ε * (y - x) / N = (y - x) * (ε / N) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.2 hxy)]
  -- the diamonds meet in common ends only
  have hloc : ∀ p c, ∀ z ∈ halfDiamond (P p) (Q p) δ c, ∃ x ∈ Icc (0 : ℝ) 1,
      ‖z - g p.1 (u p.2 x)‖ ≤ 4 * M * δ * (min x (1 - x) / N) ∧
        (min x (1 - x) = 0 → z = P p ∨ z = Q p) := by
    intro p c z hz'
    have hz := mem_halfDiamond_iff.1 hz'
    rw [← abs_chordIm_of_mem hz', chordRe_apply, chordIm_apply] at hz
    set w := (z - P p) / (Q p - P p) with hw
    replace hz : |w.im| ≤ δ * min w.re (1 - w.re) := by
      rw [mul_min_of_nonneg _ _ hδ.le, mul_sub, mul_one]
      exact le_min hz.2.1 hz.2.2
    have hwd : z = P p + w * (Q p - P p) := by
      rw [hw, div_mul_cancel₀ _ (sub_ne_zero.2 (hPQ p).symm)]
      abel
    have hmin : 0 ≤ min w.re (1 - w.re) :=
      nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hz : |w.im| ≤ _)) hδ
    obtain ⟨hx0, hx1⟩ := le_min_iff.1 hmin
    have hxI : w.re ∈ Icc (0 : ℝ) 1 := ⟨hx0, by linarith⟩
    refine ⟨w.re, hxI, ?_, fun h0 => ?_⟩
    · have a := hflat p 0 (left_mem_Icc.2 zero_le_one) _ hxI hx0
      have b := hflat p _ hxI 1 (right_mem_Icc.2 zero_le_one) hxI.2
      simp only [sub_zero] at a
      have b' : ‖g p.1 (u p.2 w.re) - P p - (w.re : ℂ) * (Q p - P p)‖ ≤
          δ / 32 * (1 - w.re) * ‖Q p - P p‖ := by
        have hneg : g p.1 (u p.2 1) - g p.1 (u p.2 w.re) - ((1 - w.re : ℝ) : ℂ) * (Q p - P p) =
            -(g p.1 (u p.2 w.re) - P p - (w.re : ℂ) * (Q p - P p)) := by
          show Q p - _ - _ = _
          push_cast
          ring
        rwa [hneg, norm_neg] at b
      have hmid : ‖g p.1 (u p.2 w.re) - P p - (w.re : ℂ) * (Q p - P p)‖ ≤
          δ / 32 * min w.re (1 - w.re) * ‖Q p - P p‖ := by
        rcases le_total w.re (1 - w.re) with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      have e : z - g p.1 (u p.2 w.re) = ((w.im : ℂ) * Complex.I) * (Q p - P p) -
          (g p.1 (u p.2 w.re) - P p - (w.re : ℂ) * (Q p - P p)) := by
        linear_combination hwd - (Q p - P p) * Complex.re_add_im w
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hd1 := mul_le_mul_of_nonneg_right (hz : |w.im| ≤ _) (norm_nonneg (Q p - P p))
      have hd2 := mul_le_mul_of_nonneg_left (hlen p).2 (mul_nonneg hδ.le hmin)
      rw [show 4 * M * δ * (min w.re (1 - w.re) / N) = 2 * (δ * min w.re (1 - w.re) * (2 * M / N))
        by ring]
      nlinarith [mul_nonneg (mul_nonneg hδ.le hmin) (norm_nonneg (Q p - P p))]
    · have hi : w.im = 0 := abs_nonpos_iff.1 ((hz : |w.im| ≤ _).trans_eq (by rw [h0, mul_zero]))
      rcases le_total w.re (1 - w.re) with h | h
      · refine Or.inl (hwd.trans ?_)
        rw [show w = 0 from Complex.ext ((min_eq_left h).symm.trans h0) hi, zero_mul, add_zero]
      · refine Or.inr (hwd.trans ?_)
        rw [show w = 1 from Complex.ext (show w.re = 1 by linarith [(min_eq_right h).symm.trans h0])
          hi, one_mul, add_sub_cancel]
  have hsep : ∀ p q, p ≠ q → ∀ c c', ∀ z ∈ halfDiamond (P p) (Q p) δ c,
      z ∈ halfDiamond (P q) (Q q) δ c' →
      (z = P p ∨ z = Q p) ∧ (z = P q ∨ z = Q q) := by
    intro p q hpq c₁ c₂ z hzp hzq
    obtain ⟨x, hx, hzx, hpend⟩ := hloc p c₁ z hzp
    obtain ⟨y, hy, hzy, hqend⟩ := hloc q c₂ z hzq
    set dx := min x (1 - x)
    set dy := min y (1 - y)
    have hdx : 0 ≤ dx := le_min hx.1 (sub_nonneg.2 hx.2)
    have hdy : 0 ≤ dy := le_min hy.1 (sub_nonneg.2 hy.2)
    have hnear : ‖g p.1 (u p.2 x) - g q.1 (u q.2 y)‖ ≤ 4 * M * δ * ((dx + dy) / N) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
      rw [norm_sub_rev _ z, add_div, mul_add]
      exact add_le_add hzx hzy
    have hη' : 0 < c - 4 * M * δ := by nlinarith [mul_pos hM0 hδ]
    have key : c * ((dx + dy) / N) ≤ ‖g p.1 (u p.2 x) - g q.1 (u q.2 y)‖ := by
      have hend : ∀ (a : Fin N) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ∀ e : ℝ, e = 0 ∨ e = 1 →
          min x (1 - x) / N ≤ |u a x - e| := by
        rintro a x hx e (rfl | rfl)
        · rw [sub_zero]
          exact le_trans (div_le_div_of_nonneg_right (by
            linarith [min_le_left x (1 - x), (Nat.cast_nonneg a.1 : (0 : ℝ) ≤ a.1)]) hN0.le)
            (le_abs_self _)
        · rw [abs_sub_comm, hu, one_sub_div hN0.ne']
          exact le_trans (div_le_div_of_nonneg_right (by
            have : ((a.1 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast a.2
            push_cast at this
            linarith [min_le_right x (1 - x)]) hN0.le) (le_abs_self _)
      rcases hdist p.1 q.1 _ (humem p.2 x hx) _ (humem q.2 y hy) with h | ⟨hij, h⟩ | ⟨e, e', he, he', h⟩
      · refine le_trans ?_ h
        refine mul_le_of_le_one_right hc.le ((div_le_one hN0).2 ?_)
        have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
        have : dx + dy ≤ 1 := by
          linarith [min_le_left x (1 - x), min_le_right x (1 - x), min_le_left y (1 - y),
            min_le_right y (1 - y)]
        linarith
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h
        rw [hu, ← sub_div, abs_div, abs_of_pos hN0]
        refine div_le_div_of_nonneg_right ?_ hN0.le
        have hne : p.2.1 ≠ q.2.1 := fun h => hpq (Prod.ext hij (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have : ((p.2.1 + 1 : ℕ) : ℝ) ≤ (q.2.1 : ℝ) := Nat.cast_le.2 hlt
          push_cast at this
          rw [abs_sub_comm]
          linarith [le_abs_self ((q.2.1 : ℝ) + y - ((p.2.1 : ℝ) + x)), min_le_right x (1 - x),
            min_le_left y (1 - y)]
        · have : ((q.2.1 + 1 : ℕ) : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_le.2 hlt
          push_cast at this
          linarith [le_abs_self ((p.2.1 : ℝ) + x - ((q.2.1 : ℝ) + y)), min_le_left x (1 - x),
            min_le_right y (1 - y)]
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h
        rw [add_div]
        exact add_le_add (hend _ x hx e he) (hend _ y hy e' he')
    have hsum : (dx + dy) / N ≤ 0 :=
      nonpos_of_mul_nonpos_right (a := c - 4 * M * δ) (by linarith [key.trans hnear]) hη'
    have h0 : dx + dy ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hsum hN0.le
      rwa [div_mul_cancel₀ _ hN0.ne', zero_mul] at this
    exact ⟨hpend (by linarith), hqend (by linarith)⟩
  -- the bends of all pieces at once
  let dev : Fin k × Fin N → ℝ → ℂ := fun p s => g p.1 (u p.2 s) - ((1 - s) • P p + s • Q p)
  have hdev0 : ∀ p, dev p 0 = 0 := fun p => by simp [dev, P]
  have hdev1 : ∀ p, dev p 1 = 0 := fun p => by simp [dev, Q]
  have hdevC : ∀ p, ContDiff ℝ 1 (dev p) := fun p =>
    ((hg p.1).comp ((contDiff_const.add contDiff_id).div_const _)).sub
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const))
  have hdevL : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dev p s - dev p t‖ ≤ δ / 32 * ‖Q p - P p‖ * |s - t| := by
    intro p s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [norm_sub_rev, abs_sub_comm]
      exact this t ht s hs (le_of_not_ge hst)
    rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_right_comm]
    refine le_of_eq_of_le (congrArg norm ?_) (hflat p s hs t ht hst)
    simp only [dev, Complex.real_smul]
    push_cast
    ring
  let bend : Fin k × Fin N → ℂ → ℂ := fun p => diamondBend δ (P p) (Q p) (dev p)
  have hsupp : ∀ p z, bend p z ≠ 0 → z ∈ openDiamond (P p) (Q p) δ := fun p z =>
    mem_openDiamond_of_diamondBend_ne_zero hδ (hdev0 p) (hdev1 p)
  have hendO : ∀ p, P p ∉ openDiamond (P p) (Q p) δ ∧ Q p ∉ openDiamond (P p) (Q p) δ := fun p => by
    simp [openDiamond, chordRe_apply, chordIm_apply,
      div_self (sub_ne_zero.2 (hPQ p).symm)]
  have honly : ∀ p q c z, p ≠ q → z ∈ halfDiamond (P p) (Q p) δ c → bend q z = 0 :=
    fun p q c z hpq hz => by
      by_contra hb
      have hO := hsupp q z hb
      obtain ⟨c', hc'⟩ := exists_mem_halfDiamond ⟨hO.1.le, hO.2.le⟩
      rcases (hsep p q hpq c c' z hz hc').2 with rfl | rfl
      exacts [(hendO q).1 hO, (hendO q).2 hO]
  have hsolo : ∀ z p q, bend p z ≠ 0 → bend q z ≠ 0 → p = q := fun z p q hp hq => by
    by_contra hpq
    have hO := hsupp p z hp
    obtain ⟨c, hc⟩ := exists_mem_halfDiamond ⟨hO.1.le, hO.2.le⟩
    exact hq (honly p q c z hpq hc)
  let H : ℂ → ℂ := fun z => z + ∑ p, bend p z
  have hH : ApproximatesLinearOn H ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      univ (1 / 2 : ℝ≥0) := by
    intro z _ w _
    show ‖z + ∑ p, bend p z - (w + ∑ p, bend p w) - (z - w)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z - w‖
    rw [add_sub_add_comm, add_sub_cancel_left, ← Finset.sum_sub_distrib]
    let F := Finset.univ.filter (fun p => bend p z ≠ 0) ∪ Finset.univ.filter (fun p => bend p w ≠ 0)
    have hF : F.card ≤ 2 := (Finset.card_union_le _ _).trans (add_le_add
      (b := 1) (d := 1)
      (Finset.card_le_one.2 fun p hp q hq =>
        hsolo z p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2)
      (Finset.card_le_one.2 fun p hp q hq =>
        hsolo w p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2))
    rw [← Finset.sum_subset (Finset.subset_univ F) fun p _ hp => by
      simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_not] at hp
      rw [hp.1, hp.2, sub_zero]]
    refine (norm_sum_le_of_le _ fun p _ => norm_diamondBend_sub_le hδ (hPQ p) hδ1
      (show 0 ≤ δ / 32 by positivity) (hdev0 p) (hdevL p) z w).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, show 8 * (δ / 32) / δ = 1 / 4 by field_simp; norm_num]
    have hF' : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF
    push_cast
    nlinarith [norm_nonneg (z - w), mul_le_mul_of_nonneg_right hF' (norm_nonneg (z - w))]
  let Φ := ApproximatesLinearOn.toHomeomorph H hH (Or.inr (by norm_num))
  have hfix : ∀ z, (∀ p, z ∉ openDiamond (P p) (Q p) δ) → Φ z = z := fun z hz => by
    show z + ∑ p, bend p z = z
    rw [Finset.sum_eq_zero fun p _ => by_contra fun h => hz p (hsupp p z h), add_zero]
  have hpiece : ∀ p, ∀ z ∈ halfDiamond (P p) (Q p) δ true ∪ halfDiamond (P p) (Q p) δ false,
      Φ z = z + bend p z := fun p z hz => by
    show z + ∑ q, bend q z = _
    rw [Finset.sum_eq_single p (fun q _ hq => hz.elim (honly p q _ z hq.symm)
      (honly p q _ z hq.symm)) (by simp)]
  refine ⟨Φ.symm, ?_, ?_, fun i a ha => ?_, fun i a c ha => ?_, fun z hz => ?_,
    fun i j a b ha hb hne c c' => ?_⟩
  · refine ⟨∑ p, (‖P p‖ + 3 * ‖Q p - P p‖) + 1, fun z hz => Φ.symm_apply_eq.2 (Eq.symm
      (hfix z fun p hO => ?_))⟩
    obtain ⟨h1, h2⟩ := hO
    rw [chordRe_apply, chordIm_apply] at h1 h2
    have h2' := h2
    set v := (z - P p) / (Q p - P p) with hv
    have hv0 : 0 ≤ v.re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1.le) hδ
    have hw : ‖v‖ ≤ 3 := (Complex.norm_le_abs_re_add_abs_im v).trans (by
      rw [abs_of_nonneg hv0]
      nlinarith [abs_nonneg v.im])
    have hz' : ‖z‖ ≤ ‖P p‖ + 3 * ‖Q p - P p‖ := by
      calc ‖z‖ = ‖P p + v * (Q p - P p)‖ := by
            rw [hv, div_mul_cancel₀ _ (sub_ne_zero.2 (hPQ p).symm), add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
    linarith [Finset.single_le_sum (f := fun p => ‖P p‖ + 3 * ‖Q p - P p‖)
      (fun p _ => by positivity) (Finset.mem_univ p)]
  · refine AntilipschitzWith.of_le_mul_dist fun z w => ?_
    have := hH z trivial w trivial
    rw [dist_eq_norm, dist_eq_norm]
    show ‖z - w‖ ≤ _ * ‖H z - H w‖
    have h' : ‖H z - H w - (z - w)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z - w‖ := this
    have h3 := norm_le_norm_add_norm_sub' (z - w) (H z - H w)
    rw [norm_sub_rev] at h'
    push_cast at h' ⊢
    linarith
  · set p : Fin k × Fin N := (i, ⟨a, ha⟩)
    have e0 : P p = g i (a / N) := congrArg (g i) (hu0 _)
    have e1 : Q p = g i ((a + 1 : ℕ) / N) := congrArg (g i) (hu1 _)
    rw [← e0, ← e1]
    refine ⟨hPQ p, fun s hs => ?_⟩
    have hmem : (1 - s) • P p + s • Q p ∈ halfDiamond (P p) (Q p) δ true :=
      segment_subset_halfDiamond (hPQ p) hδ ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
    rw [Homeomorph.symm_symm, hpiece p _ (Or.inl hmem)]
    show _ + diamondBend δ (P p) (Q p) (dev p) _ = _
    rw [diamondBend_segment (hPQ p) hs]
    simp [dev, u, p]
  · set p : Fin k × Fin N := (i, ⟨a, ha⟩)
    rw [← show P p = g i (a / N) from congrArg (g i) (hu0 _),
      ← show Q p = g i ((a + 1 : ℕ) / N) from congrArg (g i) (hu1 _)]
    refine (contDiffOn_id.add (contDiffOn_diamondBend hδ (hdevC p) c)).congr fun z hz => ?_
    refine hpiece p z ?_
    cases c
    exacts [Or.inr hz, Or.inl hz]
  · refine hfix z fun p => ?_
    have := hz p.1 p.2 p.2.2
    rwa [← show P p = g p.1 ((p.2 : ℕ) / N) from congrArg (g p.1) (hu0 _),
      ← show Q p = g p.1 (((p.2 : ℕ) + 1 : ℕ) / N) from congrArg (g p.1) (hu1 _)] at this
  · set p : Fin k × Fin N := (i, ⟨a, ha⟩)
    set q : Fin k × Fin N := (j, ⟨b, hb⟩)
    have e : ∀ (i : Fin k) (a : ℕ) (ha : a < N), P (i, ⟨a, ha⟩) = g i (a / N) ∧
        Q (i, ⟨a, ha⟩) = g i ((a + 1 : ℕ) / N) := fun i a ha =>
      ⟨congrArg (g i) (hu0 _), congrArg (g i) (hu1 _)⟩
    rw [← (e i a ha).1, ← (e i a ha).2, ← (e j b hb).1, ← (e j b hb).2]
    rintro z ⟨hz₁, hz₂⟩
    exact hsep p q (fun h => hne (Prod.ext (congrArg Prod.fst h :)
      (congrArg (fun r : Fin k × Fin N => r.2.1) h :))) c c' z hz₁ hz₂

end TuraevViro.Surfaces
