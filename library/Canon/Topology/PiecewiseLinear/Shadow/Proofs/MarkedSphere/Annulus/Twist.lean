/-
Bijections of an annulus without twist are isotopic to the identity.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Crossings

/-!
# Bijections of the annulus without twist

A piecewise-affine bijection of an annulus which fixes both rims, and carries the radial arc to an
arc that does not turn, is isotopic to the identity fixing both rims.  The image of the vertical
line in the strip is shortened: between two crossings with the outermost line that it meets, an
arc may be taken straight along that line, and the new arc is reached by an isotopy supported in a
slab.

## Main results

* `Canon.MarkedSphere.IsStripLift.exists_shortcut`: one shortening.
* `Canon.MarkedSphere.IsLoopParam.isotopicToId_of_turning_zero`: **the theorem.**
-/

noncomputable section

open Set Topology Metric Filter Function

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {γ : ℝ → E} {u : E × ℝ → E × ℝ} {F F' : ℝ × ℝ → ℝ × ℝ} {c : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The outermost line met, and the side of zero on which it is. -/
theorem exists_extreme_line (hc : c ∈ Ioo (0 : ℝ) 1) {p : ℝ → ℝ × ℝ}
    (hfin : (crossings c p).Finite) (hne : (crossings c p).Nonempty) :
    ∃ (j : ℤ) (κ : ℝ), (κ = 1 ∨ κ = -1) ∧ κ * (c + j) < 0 ∧
      (∃ t ∈ Icc (0 : ℝ) 1, (p t).1 = c + j) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (p t).1 ≠ c + j - κ := by
  set J := (fun t ↦ ⌊(p t).1⌋) '' crossings c p
  have hJf : J.Finite := hfin.image _
  have hmem : ∀ j : ℤ, j ∈ J → ∃ t ∈ Icc (0 : ℝ) 1, (p t).1 = c + j := by
    rintro j ⟨t, ⟨ht, i, hi⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [floor_eq_of_crossing hc hi]
    exact hi
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, (p t).1 = c + j → j ∈ J := fun t ht j hj ↦
    ⟨t, ⟨ht, j, hj⟩, floor_eq_of_crossing hc hj⟩
  by_cases hneg : ∃ j ∈ J, j < 0
  · obtain ⟨j, hj, hmin⟩ := hJf.exists_minimal (hne.image _)
    obtain ⟨i, hi, hi0⟩ := hneg
    have hj0 : j < 0 := by
      by_contra hn
      have := hmin hi (by omega)
      omega
    refine ⟨j, 1, Or.inl rfl, ?_, hmem j hj, fun t ht he ↦ ?_⟩
    · have : (j : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
      push_cast at this
      linarith [hc.2]
    · have := hmin (hin t ht (j - 1) (by push_cast; linarith)) (by omega)
      omega
  · push Not at hneg
    obtain ⟨j, hj, hmax⟩ := hJf.exists_maximal (hne.image _)
    refine ⟨j, -1, Or.inr rfl, ?_, hmem j hj, fun t ht he ↦ ?_⟩
    · have : (0 : ℝ) ≤ j := Int.cast_nonneg_iff.2 (hneg j hj)
      linarith [hc.1]
    · have := hmax (hin t ht (j + 1) (by push_cast; linarith)) (by omega)
      omega

namespace IsStripLift

variable (hF : IsStripLift γ u F F')
include hF

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The vertical line is carried continuously. -/
theorem continuousOn_line : ContinuousOn (fun t ↦ F (0, t)) (Icc 0 1) :=
  hF.continuousOn.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
    fun t ht ↦ ⟨mem_univ _, ht⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **One shortening.**  If the image of the vertical line meets one of the lines, an arc across
a slab carried by the lift meets them in fewer points. -/
theorem exists_shortcut (hc : c ∈ Ioo (0 : ℝ) 1) (htr : IsTransverse c fun t ↦ F (0, t))
    (hne : (crossings c fun t ↦ F (0, t)).Nonempty) :
    ∃ (a : ℝ) (b : ℝ → ℝ × ℝ), a < 0 ∧ 0 < a + 1 ∧ IsPiecewiseAffineOn b (Icc 0 1) ∧
      InjOn b (Icc 0 1) ∧ b 0 = (0, 0) ∧ b 1 = (0, 1) ∧
      MapsTo b (Ioo 0 1) (Ioo a (a + 1) ×ˢ Ioo 0 1) ∧
      IsTransverse c (fun t ↦ F (b t)) ∧
      (crossings c fun t ↦ F (b t)).ncard < (crossings c fun t ↦ F (0, t)).ncard := by
  classical
  set p : ℝ → ℝ × ℝ := fun t ↦ F (0, t)
  obtain ⟨j, κ, hκ, hκL, ⟨t₀, ht₀, hpt₀⟩, havoid⟩ := exists_extreme_line hc htr.1 hne
  set L : ℝ := c + j
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((0 : ℝ), t) ∈ strip := fun t ht ↦ ⟨mem_univ _, ht⟩
  have hends : p 0 = (0, 0) ∧ p 1 = (0, 1) := ⟨hF.bottom 0, hF.top 0⟩
  have hinner : ∀ t ∈ Icc (0 : ℝ) 1, (p t).1 = L → t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht he
    refine ⟨ht.1.lt_of_ne fun h ↦ ?_, ht.2.lt_of_ne fun h ↦ ?_⟩ <;> subst h
    · rw [hends.1] at he
      simp only at he
      rw [← he, mul_zero] at hκL
      exact lt_irrefl _ hκL
    · rw [hends.2] at he
      simp only at he
      rw [← he, mul_zero] at hκL
      exact lt_irrefl _ hκL
  have hcross : ∀ t ∈ Icc (0 : ℝ) 1, (p t).1 = L → ∃ d : ℝ × ℝ, d.1 ≠ 0 ∧
      ∀ᶠ s in 𝓝 t, p s = p t + (s - t) • d := fun t ht he ↦ htr.2 t ⟨ht, j, he⟩
  set h : ℝ × ℝ → ℝ := fun z ↦ κ * (F' z).1
  have hline : ∀ y ∈ Icc (0 : ℝ) 1, ((L, y) : ℝ × ℝ) ∈ strip := fun y hy ↦ ⟨mem_univ _, hy⟩
  set φ : ℝ → ℝ := fun y ↦ h (L, y)
  have hφc : ContinuousOn φ (Icc 0 1) := continuousOn_const.mul
    (hF.continuousOn'.comp (Continuous.prodMk continuous_const continuous_id).continuousOn hline).fst
  have hφ0 : φ 0 < 0 ∧ φ 1 < 0 := by
    have h1 := hF.invOn.1 (hline 0 ⟨le_rfl, zero_le_one⟩)
    have h2 := hF.invOn.1 (hline 1 ⟨zero_le_one, le_rfl⟩)
    rw [hF.bottom] at h1
    rw [hF.top] at h2
    simp only [φ, h, h1, h2]
    exact ⟨hκL, hκL⟩
  have hφ1 : ∀ y ∈ Icc (0 : ℝ) 1, φ y < 1 := by
    intro y hy
    have hnot : ∀ y ∈ Icc (0 : ℝ) 1, φ y ≠ 1 := by
      intro y hy he
      set t := (F' (L, y)).2
      have ht : t ∈ Icc (0 : ℝ) 1 := (hF.mapsTo' (hline y hy)).2
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) = κ := by
        rcases hκ with rfl | rfl
        exacts [⟨1, Int.cast_one⟩, ⟨-1, by norm_num⟩]
      have h1 : F' (L, y) = ((k : ℝ), t) := by
        refine Prod.ext ?_ rfl
        simp only [φ, h] at he
        rw [hk]
        rcases hκ with rfl | rfl <;> linarith
      have h2 := hF.translate k (0, t) (hmem t ht)
      have h3 := hF.invOn.2 (hline y hy)
      rw [h1] at h3
      simp only [Prod.mk_add_mk, zero_add, add_zero] at h2
      rw [h3] at h2
      refine havoid t ht ?_
      have h4 : L = (p t).1 + k := congrArg Prod.fst h2
      linarith
    by_contra hn
    obtain ⟨z, hz, hz1⟩ := intermediate_value_Icc hy.1 (hφc.mono (Icc_subset_Icc_right hy.2))
      (⟨by linarith [hφ0.1], le_of_not_gt hn⟩ : (1 : ℝ) ∈ Icc (φ 0) (φ y))
    exact hnot z ⟨hz.1, hz.2.trans hy.2⟩ hz1
  -- a place on the line where `φ` is positive
  obtain ⟨ypos, hypos, hφpos⟩ : ∃ y ∈ Icc (0 : ℝ) 1, 0 < φ y := by
    have ht₀' := hinner t₀ ht₀ hpt₀
    obtain ⟨d, hd, hev⟩ := hcross t₀ ht₀ hpt₀
    obtain ⟨r, hr, σ, hσ, hside⟩ := hF.exists_side ht₀' hd hev hκ0
    set e := if 0 < σ * d.1 then r / 2 else -(r / 2)
    have he : 0 < σ * d.1 * e := by
      simp only [e]
      split_ifs with hh
      · exact mul_pos hh (by linarith)
      · exact mul_pos_of_neg_of_neg
          (lt_of_le_of_ne (le_of_not_gt hh) (mul_ne_zero hσ hd)) (by linarith)
    have hde : |e| = r / 2 := by
      simp only [e]
      split_ifs
      · rw [abs_of_pos (by linarith)]
      · rw [abs_neg, abs_of_pos (by linarith)]
    set z : ℝ × ℝ := (L, (p t₀).2 + e)
    have hzr : dist z (p t₀) < r := by
      simp only [z, Prod.dist_eq, Real.dist_eq, ← hpt₀, sub_self, abs_zero, add_sub_cancel_left,
        hde, max_lt_iff]
      exact ⟨hr, by linarith⟩
    obtain ⟨hz2, hpos, -⟩ := hside z hzr
    refine ⟨z.2, Ioo_subset_Icc_self hz2, hpos ?_⟩
    simp only [z, p, cross, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left] at *
    rw [hpt₀, sub_self, mul_zero, sub_zero, ← mul_assoc]
    exact he
  obtain ⟨y₁, y₂, hy₁, hy₂, hy12, hz₁, hz₂, hgap⟩ :=
    exists_gap hφc hφ0.1 hφ0.2 hypos hφpos
  -- the two crossings
  have hparam : ∀ y ∈ Icc (0 : ℝ) 1, φ y = 0 →
      ∃ t ∈ Icc (0 : ℝ) 1, p t = (L, y) := by
    intro y hy he
    refine ⟨(F' (L, y)).2, (hF.mapsTo' (hline y hy)).2, ?_⟩
    have h1 : F' (L, y) = (0, (F' (L, y)).2) := Prod.ext ((mul_eq_zero.1 he).resolve_left hκ0) rfl
    show F (0, _) = _
    rw [← h1]
    exact hF.invOn.2 (hline y hy)
  obtain ⟨a₁, ha₁, hpa₁⟩ := hparam y₁ (Ioo_subset_Icc_self hy₁) hz₁
  obtain ⟨a₂, ha₂, hpa₂⟩ := hparam y₂ (Ioo_subset_Icc_self hy₂) hz₂
  obtain ⟨tu, tv, yu, yv, htu, htv, htuv, hpu, hpv, hyu, hyv, hseg⟩ :
      ∃ tu tv yu yv : ℝ, tu ∈ Icc (0 : ℝ) 1 ∧ tv ∈ Icc (0 : ℝ) 1 ∧ tu < tv ∧ p tu = (L, yu) ∧
        p tv = (L, yv) ∧ yu ∈ Ioo (0 : ℝ) 1 ∧ yv ∈ Ioo (0 : ℝ) 1 ∧
          ∀ s ∈ Ioo (0 : ℝ) 1, 0 < φ ((1 - s) * yu + s * yv) := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hlt
    · exact ⟨a₁, a₂, y₁, y₂, ha₁, ha₂, hlt, hpa₁, hpa₂, hy₁, hy₂, fun s hs ↦
        hgap _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩⟩
    · rw [heq, hpa₂] at hpa₁
      exact absurd (Prod.mk.inj hpa₁).2 hy12.ne'
    · exact ⟨a₂, a₁, y₂, y₁, ha₂, ha₁, hlt, hpa₂, hpa₁, hy₂, hy₁, fun s hs ↦
        hgap _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩⟩
  have hΔ : yv - yu ≠ 0 := fun hh ↦ htuv.ne (congrArg Prod.snd (hF.invOn.1.injOn
    (hmem tu htu) (hmem tv htv) (hpu.trans ((by rw [sub_eq_zero.1 hh]) : (L, yu) = (L, yv)) |>.trans
      hpv.symm)) :)
  have hfu : (p tu).1 = L := by rw [hpu]
  have hfv : (p tv).1 = L := by rw [hpv]
  obtain ⟨du, hdu, hevu⟩ := hcross tu htu hfu
  obtain ⟨dv, hdv, hevv⟩ := hcross tv htv hfv
  obtain ⟨ru, hru, σu, hσu, hsideu⟩ := hF.exists_side (hinner tu htu hfu) hdu hevu hκ0
  obtain ⟨rv, hrv, σv, hσv, hsidev⟩ := hF.exists_side (hinner tv htv hfv) hdv hevv hκ0
  rw [show F (0, tu) = (L, yu) from hpu] at hsideu
  rw [show F (0, tv) = (L, yv) from hpv] at hsidev
  set qu : ℝ × ℝ := (L, yu)
  set qv : ℝ × ℝ := (L, yv)
  have hsmallε : ∀ r : ℝ, 0 < r → ∀ Δ : ℝ, ∃ ε ∈ Ioo (0 : ℝ) 1, ε * |Δ| < r := fun r hr Δ ↦ by
    refine ⟨min (1 / 2) (r / (|Δ| + 1)), ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩,
      ?_⟩
    calc min (1 / 2) (r / (|Δ| + 1)) * |Δ| ≤ r / (|Δ| + 1) * |Δ| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg Δ]
  have hsu : 0 < σu * cross du (qv - qu) := by
    have hc0 : cross du (qv - qu) = du.1 * (yv - yu) := by simp [cross, qu, qv]
    rcases lt_trichotomy (σu * cross du (qv - qu)) 0 with h' | h' | h'
    · exfalso
      obtain ⟨ε, hε, hεr⟩ := hsmallε ru hru (yv - yu)
      have hz : ((L, (1 - ε) * yu + ε * yv) : ℝ × ℝ) = qu + ε • (qv - qu) := by
        ext <;> simp [qu, qv] <;> ring
      obtain ⟨-, -, hneg⟩ := hsideu (qu + ε • (qv - qu)) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.1.le]
        simp [qu, qv, Prod.norm_def, abs_nonneg, hεr])
      rw [add_sub_cancel_left, show cross du (ε • (qv - qu)) = ε * cross du (qv - qu) by
        simp [cross]; ring] at hneg
      have h1 := hneg (by nlinarith [hε.1])
      have h2 := hseg ε hε
      simp only [φ, h, hz] at h2
      linarith
    · rw [hc0] at h'
      exact absurd h' (mul_ne_zero hσu (mul_ne_zero hdu hΔ))
    · exact h'
  have hsv : 0 < σv * cross dv (qu - qv) := by
    have hc0 : cross dv (qu - qv) = dv.1 * (yu - yv) := by simp [cross, qu, qv]
    rcases lt_trichotomy (σv * cross dv (qu - qv)) 0 with h' | h' | h'
    · exfalso
      obtain ⟨ε, hε, hεr⟩ := hsmallε rv hrv (yu - yv)
      have hz : ((L, (1 - (1 - ε)) * yu + (1 - ε) * yv) : ℝ × ℝ) = qv + ε • (qu - qv) := by
        ext <;> simp [qu, qv] <;> ring
      obtain ⟨-, -, hneg⟩ := hsidev (qv + ε • (qu - qv)) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.1.le]
        simp [qu, qv, Prod.norm_def, abs_nonneg, hεr])
      rw [add_sub_cancel_left, show cross dv (ε • (qu - qv)) = ε * cross dv (qu - qv) by
        simp [cross]; ring] at hneg
      have h1 := hneg (by nlinarith [hε.1])
      have h2 := hseg (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
      simp only [φ, h, hz] at h2
      linarith
    · rw [hc0] at h'
      exact absurd h' (mul_ne_zero hσv (mul_ne_zero hdv (fun hh ↦ hΔ (by linarith))))
    · exact h'
  -- the straight piece and how short it must be
  set P : ℝ → ℝ → ℝ × ℝ := fun η s ↦ (1 - s) • (qu - η • du) + s • (qv + η • dv)
  have hPcont : Continuous fun z : ℝ × ℝ ↦ P z.1 z.2 := by fun_prop
  have hP0 : ∀ s, P 0 s = (L, (1 - s) * yu + s * yv) := fun s ↦ by
    ext <;> simp [P, qu, qv]
    ring
  have hP0y : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * yu + s * yv ∈ Ioo (0 : ℝ) 1 := fun s hs ↦ by
    have := (convex_Ioo (0 : ℝ) 1) hyu hyv (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
    simpa using this
  have hgood : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, (P η s).2 ∈ Ioo (0 : ℝ) 1 ∧
      |(P η s).1 - L| < 1 ∧ h (P η s) < 1 ∧ (0 < η → s ∈ Ioo (0 : ℝ) 1 → 0 < h (P η s)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
    have hat : Tendsto (fun z : ℝ × ℝ ↦ P z.1 z.2) (𝓝 (0, s)) (𝓝 (L, (1 - s) * yu + s * yv)) :=
      hP0 s ▸ hPcont.tendsto (0, s)
    have hy := hP0y s hs
    have h1 := hat.eventually ((isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show (L, (1 - s) * yu + s * yv) ∈ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioo 0 1 from hy))
    have h2 := hat.eventually ((isOpen_lt ((continuous_fst.sub continuous_const).abs)
      continuous_const).mem_nhds (show (L, (1 - s) * yu + s * yv) ∈
        {w : ℝ × ℝ | |w.1 - L| < 1} by simp))
    have hhc : ContinuousAt h (L, (1 - s) * yu + s * yv) :=
      continuousAt_const.mul (hF.continuousAt_inv hy).fst
    have hcomp := hhc.tendsto.comp hat
    have h3 := hcomp.eventually (gt_mem_nhds (hφ1 _ (Ioo_subset_Icc_self hy)))
    have h4 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s),
        0 < z.1 → z.2 ∈ Ioo (0 : ℝ) 1 → 0 < h (P z.1 z.2) := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · have hq : Tendsto (fun z : ℝ × ℝ ↦ P z.1 z.2) (𝓝 (0, 0)) (𝓝 qu) := by
          simpa [qu] using hat
        have hcr : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), 0 < σu * cross du (qv + z.1 • dv - qu) := by
          have : Continuous fun z : ℝ × ℝ ↦ σu * cross du (qv + z.1 • dv - qu) := by
            unfold cross; fun_prop
          exact (this.tendsto (0, 0)).eventually (lt_mem_nhds (by simpa using hsu))
        filter_upwards [hq.eventually (ball_mem_nhds qu hru), hcr] with z hz hz' _ hzs
        refine (hsideu _ hz).2.1 ?_
        have : cross du (P z.1 z.2 - qu) = z.2 * cross du (qv + z.1 • dv - qu) := by
          simp [P, cross]; ring
        rw [this, mul_left_comm]
        exact mul_pos hzs.1 hz'
      rcases hs.2.eq_or_lt with rfl | hs1
      · have hq : Tendsto (fun z : ℝ × ℝ ↦ P z.1 z.2) (𝓝 (0, 1)) (𝓝 qv) := by
          simpa [qv] using hat
        have hcr : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 1), 0 < σv * cross dv (qu - z.1 • du - qv) := by
          have : Continuous fun z : ℝ × ℝ ↦ σv * cross dv (qu - z.1 • du - qv) := by
            unfold cross; fun_prop
          exact (this.tendsto (0, 1)).eventually (lt_mem_nhds (by simpa using hsv))
        filter_upwards [hq.eventually (ball_mem_nhds qv hrv), hcr] with z hz hz' _ hzs
        refine (hsidev _ hz).2.1 ?_
        have : cross dv (P z.1 z.2 - qv) = (1 - z.2) * cross dv (qu - z.1 • du - qv) := by
          simp [P, cross]; ring
        rw [this, mul_left_comm]
        exact mul_pos (by linarith [hzs.2]) hz'
      · filter_upwards [hcomp.eventually (lt_mem_nhds (hseg s ⟨hs0, hs1⟩))] with z hz _ _
        exact hz
    filter_upwards [h1, h2, h3, h4] with z ha hb hc hd
    exact ⟨ha, hb, hc, hd⟩
  have htu' := hinner tu htu hfu
  have htv' := hinner tv htv hfv
  have hdiff : ∀ᶠ η in 𝓝 (0 : ℝ), qu - η • du ≠ qv + η • dv := by
    have : Continuous fun η : ℝ ↦ (qu - η • du) - (qv + η • dv) := by fun_prop
    exact ((this.tendsto 0).eventually_ne (by simp [qu, qv, sub_eq_zero]; exact fun hh ↦ hΔ (by
      linarith))).mono fun η hη hh ↦ hη (sub_eq_zero.2 hh)
  have hnear : ∀ᶠ η in 𝓝 (0 : ℝ), p (tu - η) = p tu + (tu - η - tu) • du ∧
      p (tv + η) = p tv + (tv + η - tv) • dv :=
    ((((continuous_const (y := tu)).sub continuous_id).tendsto' 0 tu (sub_zero _)).eventually
      hevu).and
    ((((continuous_const (y := tv)).add continuous_id).tendsto' 0 tv (add_zero _)).eventually hevv)
  obtain ⟨η, hη, ⟨hgoodη, hpu', hpv'⟩, ⟨hu0, hv1⟩, hne'⟩ := ((eventually_mem_nhdsWithin
    (s := Ioi (0 : ℝ)) (a := (0 : ℝ))).and <|
    Eventually.filter_mono nhdsWithin_le_nhds ((hgood.and hnear).and <|
      ((eventually_lt_nhds htu'.1).and (eventually_lt_nhds (sub_pos.2 htv'.2))).and <|
      hdiff)).exists
  simp only [mem_Ioi] at hη
  set u' := tu - η
  set v' := tv + η
  have hu'v' : u' < v' := by simp only [u', v']; linarith
  have hpuv : p u' = qu - η • du ∧ p v' = qv + η • dv := by
    constructor
    · rw [hpu', hpu, sub_sub_cancel_left, neg_smul, ← sub_eq_add_neg]
    · rw [hpv', hpv, add_sub_cancel_left]
  have hu'I : 0 < u' ∧ v' < 1 := ⟨sub_pos.2 hu0, by simp only [v']; linarith⟩
  set par : ℝ → ℝ := fun t ↦ (t - u') / (v' - u')
  have hpar : ∀ t ∈ Icc u' v', par t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hu'v').le,
      (div_le_one (sub_pos.2 hu'v')).2 (by linarith [ht.2])⟩
  have hparI : ∀ t ∈ Ioo u' v', par t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨div_pos (sub_pos.2 ht.1) (sub_pos.2 hu'v'),
      (div_lt_one (sub_pos.2 hu'v')).2 (by linarith [ht.2])⟩
  have hPmem : ∀ s ∈ Icc (0 : ℝ) 1, P η s ∈ strip := fun s hs ↦
    ⟨mem_univ _, Ioo_subset_Icc_self (hgoodη s hs).1⟩
  set b : ℝ → ℝ × ℝ := fun t ↦ if t ∈ Icc u' v' then F' (P η (par t)) else (0, t)
  have hbin : ∀ t ∈ Icc u' v', b t = F' (P η (par t)) := fun t ht ↦ if_pos ht
  have hbout : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo u' v' → b t = (0, t) := by
    intro t ht hnot
    by_cases htI : t ∈ Icc u' v'
    · rw [hbin t htI]
      have hP : P η (par t) = p t := by
        rcases htI.1.eq_or_lt with rfl | h1
        · simp [par, P, hpuv.1]
        rcases htI.2.eq_or_lt with rfl | h2
        · simp [par, P, hpuv.2, div_self (sub_pos.2 hu'v').ne']
        exact absurd ⟨h1, h2⟩ hnot
      rw [hP]
      exact hF.invOn.1 (hmem t ht)
    · exact if_neg htI
  have hbg : ∀ t ∈ Icc u' v', F (b t) = P η (par t) := fun t ht ↦ by
    rw [hbin t ht]
    exact hF.invOn.2 (hPmem _ (hpar t ht))
  have hmidmem : ∀ t ∈ Ioo u' v', 0 < κ * (b t).1 ∧ κ * (b t).1 < 1 := fun t ht ↦ by
    rw [hbin t (Ioo_subset_Icc_self ht)]
    exact ⟨(hgoodη _ (hpar t (Ioo_subset_Icc_self ht))).2.2.2 hη (hparI t ht),
      (hgoodη _ (hpar t (Ioo_subset_Icc_self ht))).2.2.1⟩
  -- a bound below one
  obtain ⟨M, hM0, hM1, hMb⟩ : ∃ M, 0 < M ∧ M < 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, h (P η s) < M := by
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
      (continuousOn_const.mul (hF.continuousOn'.comp
        (hPcont.comp (continuous_const.prodMk continuous_id)).continuousOn hPmem).fst :
          ContinuousOn (fun s ↦ h (P η s)) (Icc 0 1))
    refine ⟨(max (h (P η s₀)) 0 + 1) / 2, by positivity, ?_, fun s hs ↦ ?_⟩
    · linarith [max_lt (hgoodη s₀ hs₀).2.2.1 (zero_lt_one' ℝ)]
    · have h5 : h (P η s) ≤ h (P η s₀) := hmax hs
      linarith [le_max_left (h (P η s₀)) 0, max_lt (hgoodη s₀ hs₀).2.2.1 (zero_lt_one' ℝ)]
  set a := if κ = 1 then M - 1 else -M
  have ha : a < 0 ∧ 0 < a + 1 := by
    simp only [a]
    split_ifs <;> constructor <;> linarith
  refine ⟨a, b, ha.1, ha.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- piecewise affine
    have hout : ∀ D : Set ℝ, D ⊆ Icc 0 1 → (∀ t ∈ D, t ∉ Ioo u' v') →
        IsPiecewiseAffineOn b D := fun D hD hnot ↦
      (isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousAffineMap.const ℝ ℝ (0 : ℝ)).prod (ContinuousAffineMap.id ℝ ℝ)) D).congr
          fun t ht ↦ by rw [hbout t (hD ht) (hnot t ht)]; rfl
    have hP : IsPiecewiseAffineOn (fun t ↦ P η (par t)) (Icc u' v') := by
      refine (isPiecewiseAffineOn_continuousAffineMap
        (((ContinuousLinearMap.id ℝ ℝ).smulRight
          ((v' - u')⁻¹ • ((qv + η • dv) - (qu - η • du)))).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ ℝ
            ((qu - η • du) - (u' * (v' - u')⁻¹) • ((qv + η • dv) - (qu - η • du)))) _).congr
              fun t _ ↦ ?_
      simp only [P, par, ContinuousAffineMap.coe_add, Pi.add_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ContinuousAffineMap.coe_const, Function.const_apply]
      rw [div_eq_mul_inv]
      module
    have hin : IsPiecewiseAffineOn b (Icc u' v') := ((hF.pl' _
      (isCompact_Icc.image_of_continuousOn hP.1)
      (image_subset_iff.2 fun t ht ↦ hPmem _ (hpar t ht))).comp hP
        (mapsTo_image _ _)).congr fun t ht ↦ hbin t ht
    have huI : Icc u' v' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu'I.1.le hu'I.2.le
    have h12 := (hout (Icc 0 u') (Icc_subset_Icc_right (hu'v'.le.trans hu'I.2.le))
      fun t ht hm ↦ by linarith [ht.2, hm.1]).union isClosed_Icc isClosed_Icc hin
    rw [Icc_union_Icc_eq_Icc hu'I.1.le hu'v'.le] at h12
    have h123 := h12.union isClosed_Icc isClosed_Icc (hout (Icc v' 1)
      (Icc_subset_Icc_left (hu'I.1.le.trans hu'v'.le)) fun t ht hm ↦ by linarith [ht.1, hm.2])
    rwa [Icc_union_Icc_eq_Icc (hu'I.1.le.trans hu'v'.le) hu'I.2.le] at h123
  · intro t ht t' ht' he
    have key : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo u' v' ∨ (b t = (0, t) ∧ t ∉ Ioo u' v') := fun t ht ↦
      (em _).imp id fun hn ↦ ⟨hbout t ht hn, hn⟩
    rcases key t ht with h1 | ⟨h1, h1n⟩ <;> rcases key t' ht' with h2 | ⟨h2, h2n⟩
    · have hI1 := Ioo_subset_Icc_self h1
      have hI2 := Ioo_subset_Icc_self h2
      have hPe : P η (par t) = P η (par t') := by rw [← hbg t hI1, ← hbg t' hI2, he]
      have : (par t' - par t) • ((qv + η • dv) - (qu - η • du)) = 0 := by
        have := sub_eq_zero.2 hPe.symm
        rw [← this]
        simp only [P]
        module
      rcases smul_eq_zero.1 this with h5 | h5
      · simp only [par] at h5
        field_simp [(sub_pos.2 hu'v').ne'] at h5
        linarith
      · exact absurd (sub_eq_zero.1 h5).symm hne'
    · have := (hmidmem t h1).1
      rw [he, h2, mul_zero] at this
      exact absurd this (lt_irrefl _)
    · have := (hmidmem t' h2).1
      rw [← he, h1, mul_zero] at this
      exact absurd this (lt_irrefl _)
    · rw [h1, h2] at he
      exact (Prod.mk.inj he).2
  · exact hbout 0 (left_mem_Icc.2 zero_le_one) fun hm ↦ by linarith [hm.1]
  · exact hbout 1 (right_mem_Icc.2 zero_le_one) fun hm ↦ by linarith [hm.2]
  · intro t ht
    by_cases hm : t ∈ Ioo u' v'
    · have hI := Ioo_subset_Icc_self hm
      obtain ⟨h1, -⟩ := hmidmem t hm
      have h2 : κ * (b t).1 < M := by rw [hbin t hI]; exact hMb _ (hpar t hI)
      refine ⟨?_, by rw [hbin t hI]; exact (hF.snd_mem_Ioo (hgoodη _ (hpar t hI)).1).2⟩
      simp only [a]
      rcases hκ with rfl | rfl
      · simp only [if_true, one_mul] at h1 h2 ⊢
        constructor <;> linarith
      · rw [if_neg (by norm_num)]
        constructor <;> linarith
    · rw [hbout t (Ioo_subset_Icc_self ht) hm]
      exact ⟨⟨ha.1, ha.2⟩, ht⟩
  -- the crossings of the new arc
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo u' v' → F (b t) = p t := fun t ht hm ↦ by
    rw [hbout t ht hm]
  have hx : ∀ s, (P η s).1 = L + η * ((du.1 + dv.1) * s - du.1) := fun s ↦ by
    simp [P, qu, qv]
    ring
  set W := {t ∈ Ioo u' v' | (du.1 + dv.1) * par t = du.1}
  have hWs : W.Subsingleton := by
    rintro t ⟨ht, he⟩ t' ⟨ht', he'⟩
    have hsum : du.1 + dv.1 ≠ 0 := fun h0 ↦ hdu (by rw [h0, zero_mul] at he; exact he.symm)
    have h5 := mul_left_cancel₀ hsum (he.trans he'.symm)
    simp only [par] at h5
    field_simp [(sub_pos.2 hu'v').ne'] at h5
    linarith
  have hmid : ∀ t ∈ Icc u' v', ∀ i : ℤ, (F (b t)).1 = c + i → t ∈ W := by
    intro t ht i hi
    rw [hbg t ht] at hi
    have h5 := (hgoodη _ (hpar t ht)).2.1
    have hij : (P η (par t)).1 = L := by
      have h6 : |((i - j : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) := by
        simp only [L] at h5
        rw [hi] at h5
        push_cast
        linarith [(by ring_nf : |c + (i : ℝ) - (c + j)| = |(i : ℝ) - j|)]
      rw [← Int.cast_abs, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h6
      rw [hi, h6]
    rw [hx] at hij
    have h7 : (du.1 + dv.1) * par t - du.1 = 0 :=
      (mul_eq_zero.1 (by linarith : η * ((du.1 + dv.1) * par t - du.1) = 0)).resolve_left hη.ne'
    have h8 : (du.1 + dv.1) * par t = du.1 := sub_eq_zero.1 h7
    refine ⟨⟨ht.1.lt_of_ne fun h0 ↦ ?_, ht.2.lt_of_ne fun h0 ↦ ?_⟩, h8⟩
    · rw [← h0] at h8
      simp [par] at h8
      exact hdu h8.symm
    · rw [h0] at h8
      simp [par, div_self (sub_pos.2 hu'v').ne'] at h8
      exact hdv h8
  have hnew : crossings c (fun t ↦ F (b t)) ⊆ (crossings c p \ Icc u' v') ∪ W := by
    rintro t ⟨ht, i, hi⟩
    by_cases hm : t ∈ Icc u' v'
    · exact Or.inr (hmid t hm i hi)
    · refine Or.inl ⟨⟨ht, i, ?_⟩, hm⟩
      rw [← hout t ht fun h0 ↦ hm (Ioo_subset_Icc_self h0)]
      exact hi
  have hWf : W.Finite := hWs.finite
  refine ⟨⟨((htr.1.subset sdiff_subset).union hWf).subset hnew, fun t ht ↦ ?_⟩, ?_⟩
  · rcases hnew ht with ⟨⟨ht', hex⟩, hm⟩ | hW
    · obtain ⟨d, hd, hev⟩ := htr.2 t ⟨ht', hex⟩
      have hI : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨ht'.1.lt_of_ne fun h0 ↦ ?_, ht'.2.lt_of_ne fun h0 ↦ ?_⟩ <;> subst h0 <;>
          obtain ⟨i, hi⟩ := hex <;> have h1 := floor_eq_of_crossing hc hi
        · rw [hends.1] at hi h1
          simp at h1
          subst h1
          simp at hi
          linarith [hc.1]
        · rw [hends.2] at hi h1
          simp at h1
          subst h1
          simp at hi
          linarith [hc.1]
      refine ⟨d, hd, ?_⟩
      filter_upwards [hev, (isClosed_Icc (a := u') (b := v')).isOpen_compl.mem_nhds hm,
        Ioo_mem_nhds hI.1 hI.2] with s hs hs' hsI
      rw [hout s (Ioo_subset_Icc_self hsI) fun h0 ↦ hs' (Ioo_subset_Icc_self h0),
        hout t ht' fun h0 ↦ hm (Ioo_subset_Icc_self h0)]
      exact hs
    · refine ⟨(v' - u')⁻¹ • ((qv + η • dv) - (qu - η • du)), ?_, ?_⟩
      · have hsum : du.1 + dv.1 ≠ 0 := fun h0 ↦ hdu (by
          have := hW.2
          rw [h0, zero_mul] at this
          exact this.symm)
        simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, smul_eq_mul, qu, qv]
        refine mul_ne_zero (inv_ne_zero (sub_pos.2 hu'v').ne') ?_
        rw [show L + η * dv.1 - (L - η * du.1) = η * (du.1 + dv.1) by ring]
        exact mul_ne_zero hη.ne' hsum
      · filter_upwards [Ioo_mem_nhds hW.1.1 hW.1.2] with s hs
        rw [hbg s (Ioo_subset_Icc_self hs), hbg t (Ioo_subset_Icc_self hW.1)]
        simp only [P, par, div_eq_mul_inv]
        module
  · have hin : tu ∈ Icc u' v' ∧ tv ∈ Icc u' v' := by
      simp only [u', v', mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have h1 : (crossings c p \ Icc u' v') ∪ {tu, tv} ⊆ crossings c p :=
      union_subset sdiff_subset (insert_subset_iff.2
        ⟨⟨htu, j, hfu⟩, singleton_subset_iff.2 ⟨htv, j, hfv⟩⟩)
    have h2 := ncard_le_ncard h1 htr.1
    rw [ncard_union_eq (disjoint_left.2 fun t ht ht' ↦ by
        rcases ht' with rfl | rfl
        exacts [ht.2 hin.1, ht.2 hin.2])
      (htr.1.subset sdiff_subset) (toFinite _), ncard_pair htuv.ne] at h2
    have h3 := (ncard_le_ncard hnew ((htr.1.subset sdiff_subset).union hWf)).trans
      (ncard_union_le _ _)
    have h4 : W.ncard ≤ 1 := (ncard_le_one hWf).2 fun a ha b hb ↦ hWs ha hb
    omega

end IsStripLift

/-- The straight case, or an induction on the crossings. -/
theorem IsLoopParam.isotopicToId_of_crossings (h : IsLoopParam γ S) (hc : c ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) : ∀ {u : E × ℝ → E × ℝ} {F F' : ℝ × ℝ → ℝ × ℝ},
    IsPiecewiseAffineBijOn u (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) →
    EqOn u id (S ×ˢ ({0, 1} : Set ℝ)) → IsStripLift γ u F F' →
    IsTransverse c (fun t ↦ F (0, t)) → (crossings c fun t ↦ F (0, t)).ncard ≤ n →
      IsotopicToId (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ ({0, 1} : Set ℝ)) u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u F F' hu hfix hF htr hn
    set p : ℝ → ℝ × ℝ := fun t ↦ F (0, t)
    set A := S ×ˢ Icc (0 : ℝ) 1
    set R := S ×ˢ ({0, 1} : Set ℝ)
    have hRA : R ⊆ A := prod_mono subset_rfl fun t ht ↦ by rcases ht with rfl | rfl <;> simp
    have hRid : ∀ {d : E × ℝ → E × ℝ}, IsotopicToId A R d → EqOn d id R := fun hd y hy ↦
      hd.eq_self hy (hRA hy)
    have hline : ∀ t ∈ Icc (0 : ℝ) 1, ((0 : ℝ), t) ∈ strip := fun t ht ↦ ⟨mem_univ _, ht⟩
    by_cases hne : (crossings c p).Nonempty
    · obtain ⟨a, b, ha, ha', hb, hbi, hb0, hb1, hbm, htr', hlt⟩ := hF.exists_shortcut hc htr hne
      obtain ⟨d, d', hd, hd', hdinv, hdb⟩ := h.exists_slab_factor ha ha' hb hbi hb0 hb1 hbm
      have hu₁ : IsPiecewiseAffineBijOn (u ∘ d) A A := hu.comp hd.isPiecewiseAffineBijOn
      have hfix₁ : EqOn (u ∘ d) id R := fun y hy ↦ by
        rw [comp_apply, hRid hd hy]
        exact hfix hy
      have hbs : MapsTo b (Icc 0 1) strip := fun t ht ↦ by
        refine ⟨mem_univ _, ?_⟩
        rcases ht.1.eq_or_lt with rfl | h0
        · simp [hb0]
        rcases ht.2.eq_or_lt with rfl | h1
        · simp [hb1]
        exact Ioo_subset_Icc_self (hbm ⟨h0, h1⟩).2
      have hg : ContinuousOn (fun t ↦ F (b t)) (Icc 0 1) := hF.continuousOn.comp hb.1 hbs
      have hgl : ∀ t ∈ Icc (0 : ℝ) 1,
          annulusMap γ (F (b t)) = (u ∘ d) (annulusMap γ (0, t)) := fun t ht ↦ by
        rw [comp_apply, hdb t ht]
        exact hF.lift _ (hbs ht)
      obtain ⟨G, G', hG⟩ := h.exists_stripLift hu₁ hfix₁ hg.fst
        (fun t ht ↦ congrArg Prod.fst (hgl t ht)) (by simp [hb0, hF.bottom])
        (by simp [hb1, hF.top])
      have heq : EqOn (fun t ↦ G (0, t)) (fun t ↦ F (b t)) (Icc 0 1) :=
        hG.eqOn_line h hg hgl (by simp [hb0, hF.bottom])
      have hcr : crossings c (fun t ↦ G (0, t)) = crossings c (fun t ↦ F (b t)) := by
        ext t
        exact and_congr_right fun ht ↦ by rw [heq ht]
      have hiso : IsotopicToId A R (u ∘ d) := by
        refine ih (crossings c fun t ↦ F (b t)).ncard (hlt.trans_le hn) hu₁ hfix₁ hG
          ⟨hcr ▸ htr'.1, fun t ht ↦ ?_⟩ (le_of_eq (congrArg ncard hcr))
        rw [hcr] at ht
        obtain ⟨v, hv, hev⟩ := htr'.2 t ht
        have hI : t ∈ Ioo (0 : ℝ) 1 := by
          obtain ⟨ht', i, hi⟩ := ht
          refine ⟨ht'.1.lt_of_ne fun h0 ↦ ?_, ht'.2.lt_of_ne fun h0 ↦ ?_⟩ <;> subst h0 <;>
            have h1 := floor_eq_of_crossing hc hi
          · simp [hb0, hF.bottom] at hi h1
            subst h1
            simp at hi
            linarith [hc.1]
          · simp [hb1, hF.top] at hi h1
            subst h1
            simp at hi
            linarith [hc.1]
        refine ⟨v, hv, ?_⟩
        filter_upwards [hev, Icc_mem_nhds hI.1 hI.2] with s hs hsI
        have e1 : G (0, s) = F (b s) := heq hsI
        have e2 : G (0, t) = F (b t) := heq (Ioo_subset_Icc_self hI)
        show G (0, s) = G (0, t) + (s - t) • v
        rw [e1, e2]
        exact hs
      refine (hiso.comp hd').congr fun y hy ↦ ?_
      simp only [comp_apply, hdinv.2 hy]
    · -- no crossings
      have hpl : IsPiecewiseAffineOn p (Icc 0 1) := by
        have hm : MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc 0 1) (slab 0) := fun t ht ↦
          ⟨by simp, ht⟩
        have hline' : IsPiecewiseAffineOn (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc 0 1) :=
          isPiecewiseAffineOn_continuousAffineMap
            ((ContinuousAffineMap.const ℝ ℝ (0 : ℝ)).prod (ContinuousAffineMap.id ℝ ℝ)) _
        have hv : IsPiecewiseAffineOn (fun t ↦ u (annulusMap γ (0, t))) (Icc 0 1) :=
          hu.isPiecewiseAffineOn.comp ((h.isPiecewiseAffineOn_annulusMap isCompact_slab).comp
            hline' hm) fun t ht ↦ h.annulusMap_mem (hline t ht)
        have hfst : IsPiecewiseAffineOn (fun t ↦ (u (annulusMap γ (0, t))).1) (Icc 0 1) :=
          (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp hv (mapsTo_univ _ _)
        have hsnd : IsPiecewiseAffineOn (fun t ↦ (u (annulusMap γ (0, t))).2) (Icc 0 1) :=
          (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap univ).comp hv (mapsTo_univ _ _)
        exact ((h.isPiecewiseAffineOn_lift isCompact_Icc hF.continuousOn_line.fst hfst
          fun t ht ↦ congrArg Prod.fst (hF.lift _ (hline t ht))).prodMk hsnd).congr fun t ht ↦
            Prod.ext rfl (Prod.ext_iff.1 (hF.lift _ (hline t ht))).2
      have hin : MapsTo p (Ioo 0 1) (Ioo (c - 1) (c - 1 + 1) ×ˢ Ioo 0 1) := by
        intro t ht
        have htI := Ioo_subset_Icc_self ht
        have hne0 : ∀ i : ℤ, ∀ s ∈ Icc (0 : ℝ) 1, (p s).1 ≠ c + i :=
          fun i s hs he ↦ hne ⟨s, hs, i, he⟩
        have hconn : IsPreconnected ((fun s ↦ (p s).1) '' Icc 0 1) :=
          isPreconnected_Icc.image _ hpl.1.fst
        have h0 : (0 : ℝ) ∈ (fun s ↦ (p s).1) '' Icc 0 1 :=
          ⟨0, left_mem_Icc.2 zero_le_one, by simp [p, hF.bottom]⟩
        have hpt : (p t).1 ∈ (fun s ↦ (p s).1) '' Icc 0 1 := mem_image_of_mem _ htI
        rw [sub_add_cancel]
        refine ⟨⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩, (hF.snd_mem_Ioo (z := (0, t)) ht).1⟩
        · obtain ⟨s, hs, he⟩ := hconn.Icc_subset hpt h0 ⟨hle, by linarith [hc.2]⟩
          exact hne0 (-1) s hs (by push_cast; linarith)
        · obtain ⟨s, hs, he⟩ := hconn.Icc_subset h0 hpt ⟨hc.1.le, hle⟩
          exact hne0 0 s hs (by push_cast; linarith)
      have hpi : InjOn p (Icc 0 1) := fun s hs t ht he ↦
        (Prod.mk.inj (hF.invOn.1.injOn (hline s hs) (hline t ht) he)).2
      obtain ⟨d, d', hd, hd', hdinv, hdb⟩ := h.exists_slab_factor (a := c - 1) (by linarith [hc.2])
        (by linarith [hc.1]) hpl hpi (hF.bottom 0) (hF.top 0) hin
      have hu₁ : IsPiecewiseAffineBijOn (d' ∘ u) A A := hd'.isPiecewiseAffineBijOn.comp hu
      have hfix₁ : EqOn (d' ∘ u) id R := fun y hy ↦ by
        rw [comp_apply, hfix hy]
        exact hRid hd' hy
      have hl : ∀ t ∈ Icc (0 : ℝ) 1,
          annulusMap γ (0, t) = (d' ∘ u) (annulusMap γ (0, t)) := fun t ht ↦ by
        rw [comp_apply, ← hF.lift _ (hline t ht), ← hdb t ht]
        exact (hdinv.1 (h.annulusMap_mem (hline t ht))).symm
      obtain ⟨G, G', hG⟩ := h.exists_stripLift hu₁ hfix₁ (f := fun _ ↦ 0) continuousOn_const
        (fun t ht ↦ congrArg Prod.fst (hl t ht)) rfl rfl
      have hiso : IsotopicToId A R (d' ∘ u) := hG.isotopicToId_of_line h
        (hG.eqOn_line h (p := fun t ↦ ((0 : ℝ), t)) (by fun_prop) hl rfl)
      refine (hd.comp hiso).congr fun y hy ↦ ?_
      simp only [comp_apply, hdinv.2 (hu.bijOn.mapsTo hy)]

/-- **No twist, no isotopy class.**  A bijection of an annulus fixing both rims which carries the
radial arc at the start of the loop to an arc of turning zero is isotopic to the identity fixing
both rims. -/
theorem IsLoopParam.isotopicToId_of_turning_zero (h : IsLoopParam γ S)
    (hu : IsPiecewiseAffineBijOn u (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn u id (S ×ˢ ({0, 1} : Set ℝ))) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfl : ∀ t ∈ Icc (0 : ℝ) 1, loopCover γ (f t) = (u (annulusMap γ (0, t))).1)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    IsotopicToId (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ ({0, 1} : Set ℝ)) u := by
  obtain ⟨F, F', hF⟩ := h.exists_stripLift hu hfix hf hfl hf0 hf1
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ((0 : ℝ), t) ∈ strip := fun t ht ↦ ⟨mem_univ _, ht⟩
  have hfst : IsPiecewiseAffineOn (fun t ↦ (u (annulusMap γ (0, t))).1) (Icc 0 1) := by
    have hm : MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc 0 1) (slab 0) := fun t ht ↦ ⟨by simp, ht⟩
    exact (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp
      (hu.isPiecewiseAffineOn.comp ((h.isPiecewiseAffineOn_annulusMap isCompact_slab).comp
        ((isPiecewiseAffineOn_continuousAffineMap
          ((ContinuousAffineMap.const ℝ ℝ (0 : ℝ)).prod (ContinuousAffineMap.id ℝ ℝ)) _).congr
            fun t _ ↦ rfl) hm) fun t ht ↦ h.annulusMap_mem (hline t ht)) (mapsTo_univ _ _)
  have hx : IsPiecewiseAffineOn (fun t ↦ (F (0, t)).1) (Icc 0 1) :=
    h.isPiecewiseAffineOn_lift isCompact_Icc hF.continuousOn_line.fst hfst
      fun t ht ↦ congrArg Prod.fst (hF.lift _ (hline t ht))
  obtain ⟨c, hc, hfin, htr⟩ := exists_isTransverse
    (p := fun t ↦ F (0, t)) (by
      have hsnd : IsPiecewiseAffineOn (fun t ↦ (F (0, t)).2) (Icc 0 1) := by
        have hm : MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc 0 1) (slab 0) := fun t ht ↦ ⟨by simp, ht⟩
        exact ((isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap univ).comp
          (hu.isPiecewiseAffineOn.comp ((h.isPiecewiseAffineOn_annulusMap isCompact_slab).comp
            ((isPiecewiseAffineOn_continuousAffineMap
              ((ContinuousAffineMap.const ℝ ℝ (0 : ℝ)).prod (ContinuousAffineMap.id ℝ ℝ)) _).congr
                fun t _ ↦ rfl) hm) fun t ht ↦ h.annulusMap_mem (hline t ht))
          (mapsTo_univ _ _)).congr fun t ht ↦ (Prod.ext_iff.1 (hF.lift _ (hline t ht))).2
      exact (hx.prodMk hsnd).congr fun t _ ↦ rfl)
    (by simp [hF.bottom]) (by simp [hF.top])
  exact h.isotopicToId_of_crossings hc _ hu hfix hF ⟨hfin, htr⟩ le_rfl

end Canon.MarkedSphere
