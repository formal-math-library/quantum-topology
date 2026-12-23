/-
Bijections of a two-sphere with at most three marked points.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Enlarge
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Normalise
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.TwoPoints

/-!
# Bijections of a two-sphere with at most three marked points

A bijection which fixes three points and is the identity near one of them is isotopic to the
identity fixing them: off a small disc about this point it is a bijection of the square with two
marked points, so it agrees up to an isotopy with one moving only points of a disc about the first
point, which is shrunk to that point.  With linear germs it follows that the bijections fixing at
most three points make at most two classes.

## Main results

* `Canon.MarkedSphere.isotopicToId_of_germ_eq_id`: the identity germ.
* `Canon.MarkedSphere.isotopicToId_or_isotopicToId_comp`: at most two classes.
-/

noncomputable section

open Set Topology Metric Filter Matrix

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S P : Set E}
  {φ : (Fin 3 → ℝ) → E}

/-- The compression of a large square onto the unit square, the identity on a smaller one. -/
theorem exists_compression {R R' : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hR' : 1 ≤ R') :
    ∃ κ : (Fin 2 → ℝ) → Fin 2 → ℝ, IsPiecewiseAffineBijOn κ (closedBall 0 R') (plBall 2) ∧
      (∀ x, ‖x‖ ≤ R → κ x = x) ∧ (∀ x, ‖κ x‖ = 1 ↔ ‖x‖ = R') ∧
      ∀ x ∈ closedBall (0 : Fin 2 → ℝ) R', ‖κ x‖ ≤ R → κ x = x := by
  set s := (1 - R) / (R' - R)
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hsR : s * (R' - R) = 1 - R := div_mul_cancel₀ _ (by linarith)
  set k : ℝ → ℝ := fun u ↦ max (min u (R + s * (u - R))) (-R + s * (u + R))
  have hin : ∀ u, |u| ≤ R → k u = u := fun u hu ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    simp only [k]
    rw [min_eq_left (by nlinarith), max_eq_left (by nlinarith)]
  have hhigh : ∀ u, R ≤ u → k u = R + s * (u - R) := fun u hu ↦ by
    simp only [k]
    rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
  have hlow : ∀ u, u ≤ -R → k u = -R + s * (u + R) := fun u hu ↦ by
    simp only [k]
    exact max_eq_right ((min_le_left _ _).trans (by nlinarith))
  have hmono : StrictMono k := fun u w h ↦ max_lt_max
    (min_lt_min h (by nlinarith)) (by nlinarith)
  have hodd : ∀ u, |k u| = k |u| := fun u ↦ by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      rcases le_total u R with h' | h'
      · rw [hin u (by rw [abs_of_nonneg h]; exact h'), abs_of_nonneg h]
      · exact abs_of_nonneg (by rw [hhigh u h']; nlinarith)
    · rw [abs_of_nonpos h]
      rcases le_total (-R) u with h' | h'
      · have h3 : |u| ≤ R := by rw [abs_of_nonpos h]; linarith
        rw [hin u h3, hin (-u) (by rwa [abs_neg]), abs_of_nonpos h]
      · rw [hlow u h', hhigh (-u) (by linarith), abs_of_nonpos (by nlinarith)]
        ring
  have hkR' : k R' = 1 := by rw [hhigh R' (by linarith)]; linarith
  have hkc : Continuous k := by fun_prop
  set κ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x i ↦ k (x i)
  have hnorm : ∀ x : Fin 2 → ℝ, ‖κ x‖ = k ‖x‖ := fun x ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg ?_).2 fun i ↦ ?_) ?_
    · exact (abs_nonneg (k ‖x‖)).trans_eq (by rw [hodd, abs_norm])
    · rw [Real.norm_eq_abs, show κ x i = k (x i) from rfl, hodd]
      exact hmono.monotone ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x i))
    · have h01 : ‖x‖ = |x 0| ∨ ‖x‖ = |x 1| := by
        have h0 := norm_le_pi_norm x 0
        have h1 := norm_le_pi_norm x 1
        rw [Real.norm_eq_abs] at h0 h1
        rcases le_total |x 0| |x 1| with h | h
        · refine .inr (le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) h1)
          fin_cases i <;> simp [h]
        · refine .inl (le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) h0)
          fin_cases i <;> simp [h]
      rcases h01 with h | h <;> rw [h, ← hodd, ← Real.norm_eq_abs] <;>
        exact norm_le_pi_norm (κ x) _
  have hpl : IsPiecewiseAffineOn κ (closedBall 0 R') := isPiecewiseAffineOn_pi fun i ↦ by
    let π : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) i).toContinuousAffineMap
    let l : ℝ → ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) := fun c ↦ ContinuousAffineMap.const ℝ _ c +
      s • (π - ContinuousAffineMap.const ℝ _ c)
    exact (((isPiecewiseAffineOn_continuousAffineMap π _).min
      (isPiecewiseAffineOn_continuousAffineMap (l R) _)).max
      (isPiecewiseAffineOn_continuousAffineMap (l (-R)) _)).congr
        fun x _ ↦ by simp [κ, k, π, l]
  have hinx : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R → κ x = x := fun x hx ↦
    funext fun i ↦ hin _ ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans hx))
  refine ⟨κ, ⟨hpl, fun x hx ↦ ?_, fun x _ y _ h ↦ funext fun i ↦ hmono.injective (congrFun h i),
    fun y hy ↦ ?_⟩, hinx, fun x ↦ by rw [hnorm, ← hkR']; exact hmono.injective.eq_iff,
    fun x _ hxR ↦ hinx x ?_⟩
  · rw [plBall_eq_closedBall, mem_closedBall_zero_iff, hnorm, ← hkR']
    exact hmono.monotone (mem_closedBall_zero_iff.1 hx)
  · have hk' : k (-R') = -1 := by rw [hlow _ (by linarith)]; linarith
    have hsurj : ∀ i, y i ∈ k '' Icc (-R') R' := fun i ↦
      intermediate_value_Icc (by linarith) hkc.continuousOn
        (by rw [hk', hkR']; exact abs_le.1 (hy i))
    choose x hx hxy using hsurj
    exact ⟨x, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦
      (Real.norm_eq_abs _).trans_le (abs_le.2 (hx i))), funext hxy⟩
  · by_contra h
    rw [hnorm, ← hin R (abs_of_nonneg hR).le] at hxR
    exact absurd (hmono.le_iff_le.1 hxR) h

variable (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) S)

include hφ

/-- **The identity germ at one of three points.** -/
theorem isotopicToId_of_germ_eq_id {h : E → E} (hh : IsPiecewiseAffineBijOn h S S)
    {j : (Fin 2 → ℝ) → E} {D : Set E} (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ S)
    (hgerm : ∀ᶠ x in 𝓝 0, h (j x) = j x) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hpr : p ≠ j 0) (hqr : q ≠ j 0) (hhp : h p = p) (hhq : h q = q) :
    IsotopicToId S {j 0, p, q} h := by
  classical
  set hS := isConvexUnion_sphere hφ
  have hball : ∀ {r : ℝ}, r ≤ 1 → closedBall (0 : Fin 2 → ℝ) r ⊆ plBall 2 := fun h ↦
    plBall_eq_closedBall 2 ▸ closedBall_subset_closedBall h
  have h0b : (0 : Fin 2 → ℝ) ∈ plBall 2 := (Ends.zero_mem_plBall_sdiff 1).1
  have hjc := hj.isPiecewiseAffineOn.1
  -- a small disc about the first point
  obtain ⟨ε, hε, hεsub⟩ := nhds_basis_closedBall.eventually_iff.1
    (hgerm.and (Filter.eventually_of_mem (ball_mem_nhds (0 : Fin 2 → ℝ) one_pos) fun _ h ↦ h))
  have hε1 : ε < 1 := by
    have := (hεsub (x := fun _ ↦ ε) (mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg hε.le).2 fun i ↦ (Real.norm_of_nonneg hε.le).le))).2
    have h1 := (norm_le_pi_norm (fun _ : Fin 2 ↦ ε) 0).trans_lt (mem_ball_zero_iff.1 this)
    rwa [Real.norm_of_nonneg hε.le] at h1
  have hfix : ∀ x, ‖x‖ ≤ ε → h (j x) = j x := fun x hx ↦
    (hεsub (mem_closedBall_zero_iff.2 hx)).1
  obtain ⟨η, hη, hηε, hηp, hηq⟩ : ∃ η, 0 < η ∧ η < ε ∧ p ∉ j '' closedBall 0 η ∧
      q ∉ j '' closedBall 0 η := by
    have hne : ∀ a, a ≠ j 0 → ∀ᶠ η in 𝓝[>] (0 : ℝ), a ∉ j '' closedBall 0 η := fun a ha ↦ by
      by_cases haD : a ∈ D
      · obtain ⟨x, hx, rfl⟩ := hj.bijOn.surjOn haD
        have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ ha (by rw [h])
        filter_upwards [Ioo_mem_nhdsGT (lt_min hx0 one_pos)] with η hη
        rintro ⟨y, hy, e⟩
        rw [hj.bijOn.injOn (hball (hη.2.le.trans (min_le_right _ _)) hy) hx e,
          mem_closedBall_zero_iff] at hy
        linarith [hη.2.trans_le (min_le_left ‖x‖ 1)]
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
        rintro ⟨y, hy, rfl⟩
        exact haD (hj.bijOn.mapsTo (hball hη.2.le hy))
    obtain ⟨η, ⟨hp', hq'⟩, hη⟩ :=
      (((hne p hpr).and (hne q hqr)).and (Ioo_mem_nhdsGT hε)).exists
    exact ⟨η, hη.1, hη.2, hp', hq'⟩
  -- the rest of the sphere
  set D₂ := S \ j '' ball 0 η
  have hD₂ : Ends.IsPLCell 1 D₂ (j '' sphere 0 η) :=
    isPLCell_compl hφ hj hD hη (hηε.trans hε1)
  obtain ⟨ψ, p', hψ, hp', hpψ, hψs, -⟩ := hD₂.exists_chart
  have hjη : ∀ x ∈ ball (0 : Fin 2 → ℝ) η, h (j x) = j x := fun x hx ↦
    hfix x ((mem_ball_zero_iff.1 hx).le.trans hηε.le)
  have hjsubS : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) ε, j x ∈ S := fun x hx ↦
    hD (hj.bijOn.mapsTo (hball hε1.le hx))
  have hhD₂ : BijOn h D₂ D₂ := by
    refine ⟨fun y hy ↦ ⟨hh.bijOn.mapsTo hy.1, ?_⟩, hh.bijOn.injOn.mono sdiff_subset, fun y hy ↦ ?_⟩
    · rintro ⟨x, hx, e⟩
      exact hy.2 ⟨x, hx, hh.bijOn.injOn (hjsubS x (closedBall_subset_closedBall hηε.le
        (ball_subset_closedBall hx))) hy.1 (by rw [hjη x hx, e])⟩
    · obtain ⟨z, hz, rfl⟩ := hh.bijOn.surjOn hy.1
      exact ⟨z, ⟨hz, fun ⟨x, hx, e⟩ ↦ hy.2 ⟨x, hx, by rw [← e, hjη x hx]⟩⟩, rfl⟩
  have hhD₂' : IsPiecewiseAffineBijOn h D₂ D₂ :=
    ⟨hh.isPiecewiseAffineOn.mono sdiff_subset, hhD₂⟩
  set e₀ := p' ∘ h ∘ ψ
  have he₀ : IsPiecewiseAffineBijOn e₀ (plBall 2) (plBall 2) := hp'.comp (hhD₂'.comp hψ)
  have hψe : ∀ x ∈ plBall 2, ψ (e₀ x) = h (ψ x) := fun x hx ↦
    hpψ.2 (hhD₂.mapsTo (hψ.bijOn.mapsTo hx))
  -- the bijection is the identity near the rim
  have hεball : ball (0 : Fin 2 → ℝ) ε ⊆ plBall 2 :=
    ball_subset_closedBall.trans (hball hε1.le)
  set Z := plBall 2 ∩ ψ ⁻¹' (S \ j '' ball 0 ε)
  have hZ : IsCompact Z :=
    (isCompact_plBall 2).of_isClosed_subset (hψ.isPiecewiseAffineOn.1.preimage_isClosed_of_isClosed
      (isCompact_plBall 2).isClosed (isClosed_sdiff_image hφ isOpen_ball (hjc.mono hεball)
        (hj.bijOn.injOn.mono hεball) fun x hx ↦ hD (hj.bijOn.mapsTo (hεball hx))))
      inter_subset_left
  have hZlt : ∀ x ∈ Z, ‖x‖ < 1 := fun x hx ↦ by
    have h1 := hx.1
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at h1
    refine h1.lt_of_ne fun h ↦ ?_
    obtain ⟨y, hy, e⟩ := hψs.bijOn.mapsTo
      (show x ∈ plSphere 1 by rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]; exact h)
    exact hx.2.2 ⟨y, mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hy).trans_lt hηε), e⟩
  have hpD₂ : p ∈ D₂ := ⟨hp, fun h ↦ hηp (image_mono ball_subset_closedBall h)⟩
  have hqD₂ : q ∈ D₂ := ⟨hq, fun h ↦ hηq (image_mono ball_subset_closedBall h)⟩
  set p₀ := p' p
  set q₀ := p' q
  have hinside : ∀ a ∈ D₂, a ∉ j '' closedBall 0 η → ‖p' a‖ < 1 := fun a ha ha' ↦ by
    have h1 := hp'.bijOn.mapsTo ha
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at h1
    refine h1.lt_of_ne fun h ↦ ha' ?_
    rw [← hpψ.2 ha]
    exact image_mono sphere_subset_closedBall (hψs.bijOn.mapsTo
      (by rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]; exact h))
  obtain ⟨R₁, hR₁, hR₁Z⟩ : ∃ R₁ < 1, ∀ x ∈ Z, ‖x‖ ≤ R₁ := by
    rcases Z.eq_empty_or_nonempty with hne | hne
    · exact ⟨0, one_pos, by simp [hne]⟩
    · obtain ⟨z, hz, hzmax⟩ := hZ.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z‖, hZlt z hz, fun x hx ↦ hzmax hx⟩
  set R := max (max R₁ (1 / 2)) (max ‖p₀‖ ‖q₀‖)
  have hR1 : R < 1 := max_lt (max_lt hR₁ (by norm_num))
    (max_lt (hinside p hpD₂ hηp) (hinside q hqD₂ hηq))
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right R₁ _).trans (le_max_left _ _))
  have hout₀ : ∀ x ∈ plBall 2, R < ‖x‖ → h (ψ x) = ψ x ∧ e₀ x = x := fun x hx hxR ↦ by
    have hxZ : ψ x ∈ j '' ball 0 ε := by
      by_contra hn
      exact absurd (hR₁Z x ⟨hx, (hψ.bijOn.mapsTo hx).1, hn⟩)
        (not_le.2 (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hxR))
    obtain ⟨y, hy, e⟩ := hxZ
    have h1 : h (ψ x) = ψ x := by rw [← e]; exact hfix y (mem_ball_zero_iff.1 hy).le
    exact ⟨h1, by simp only [e₀, Function.comp_apply, h1]; exact hpψ.1 hx⟩
  set e : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ if ‖x‖ ≤ 1 then e₀ x else x
  have hmem : ∀ {x : Fin 2 → ℝ}, ‖x‖ ≤ 1 → x ∈ plBall 2 := fun h ↦
    (plBall_eq_closedBall 2).ge (mem_closedBall_zero_iff.2 h)
  have heout : ∀ x, R ≤ ‖x‖ → e x = x := by
    have hlt : ∀ x : Fin 2 → ℝ, R < ‖x‖ → e x = x := fun x hx ↦ by
      simp only [e]
      split_ifs with h1
      · exact (hout₀ x (hmem h1) hx).2
      · rfl
    intro x hx
    rcases hx.eq_or_lt with hx' | hx'
    · -- on the sphere of radius `R`, by continuity
      have hx1 : ‖x‖ < 1 := hx' ▸ hR1
      simp only [e, if_pos hx1.le]
      have hc : ContinuousAt e₀ x := he₀.isPiecewiseAffineOn.1.continuousAt
        (plBall_eq_closedBall 2 ▸ closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hx1))
      have ht : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] 1) (𝓝 x) :=
        ((continuous_id.smul continuous_const).tendsto' 1 x (one_smul _ _)).mono_left
          nhdsWithin_le_nhds
      refine tendsto_nhds_unique (hc.tendsto.comp ht) (Tendsto.congr' ?_ ht)
      filter_upwards [ht.eventually (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hx1 : x ∈ ball (0 : Fin 2 → ℝ) 1)), self_mem_nhdsWithin] with t ht1 ht0
      refine (hout₀ _ (hmem (mem_ball_zero_iff.1 ht1).le) ?_).2.symm
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt ht0)), ← hx']
      exact lt_mul_of_one_lt_left hR0 ht0
    · exact hlt x hx'
  have heR : EqOn e e₀ (closedBall 0 R) := fun x hx ↦
    if_pos ((mem_closedBall_zero_iff.1 hx).trans hR1.le)
  have hbR : BijOn e₀ (closedBall 0 R) (closedBall 0 R) := by
    refine ⟨fun x hx ↦ ?_, he₀.bijOn.injOn.mono (hball hR1.le), fun y hy ↦ ?_⟩
    · by_contra hn
      rw [mem_closedBall_zero_iff, not_le] at hn
      have hxb := hball hR1.le hx
      have h1 := he₀.bijOn.injOn (he₀.bijOn.mapsTo hxb) hxb
        (hout₀ _ (he₀.bijOn.mapsTo hxb) hn).2
      rw [h1] at hn
      exact not_le.2 hn (mem_closedBall_zero_iff.1 hx)
    · obtain ⟨x, hx, rfl⟩ := he₀.bijOn.surjOn (hball hR1.le hy)
      refine ⟨x, ?_, rfl⟩
      by_contra hn
      rw [mem_closedBall_zero_iff, not_le] at hn
      rw [(hout₀ x hx hn).2, mem_closedBall_zero_iff] at hy
      exact not_le.2 hn hy
  have he : IsPiecewiseAffineBijOn e (closedBall 0 R) (closedBall 0 R) :=
    (⟨he₀.isPiecewiseAffineOn.mono (hball hR1.le), hbR⟩ : IsPiecewiseAffineBijOn e₀ _ _).congr heR
  have hp₀R : ‖p₀‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hq₀R : ‖q₀‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hep : e p₀ = p₀ := by
    rw [heR (mem_closedBall_zero_iff.2 hp₀R)]
    simp only [e₀, Function.comp_apply, p₀, hpψ.2 hpD₂, hhp]
  have heq : e q₀ = q₀ := by
    rw [heR (mem_closedBall_zero_iff.2 hq₀R)]
    simp only [e₀, Function.comp_apply, q₀, hpψ.2 hqD₂, hhq]
  have hp₀q₀ : p₀ ≠ q₀ := fun h' ↦ hpq (by rw [← hpψ.2 hpD₂, ← hpψ.2 hqD₂]; exact congrArg ψ h')
  obtain ⟨R', T, T', hRR', h1R', hT, hT', hTinv, hTr, hTout, hiso⟩ :=
    exists_core_fixing he heout hR0 hp₀q₀ hep heq 1
  -- back to the sphere
  obtain ⟨κ, hκ, hκR, hκrim, hκinv⟩ := exists_compression hR0.le hR1 h1R'
  obtain ⟨κ', hκ', hκκ'⟩ := (isConvexUnion_closedBall R').exists_inverse hκ
  set Ψ := ψ ∘ κ
  set Ψ' := κ' ∘ p'
  have hΨ : IsPiecewiseAffineBijOn Ψ (closedBall 0 R') D₂ := hψ.comp hκ
  have hΨ' : IsPiecewiseAffineBijOn Ψ' D₂ (closedBall 0 R') := hκ'.comp hp'
  have hΨinv : InvOn Ψ' Ψ (closedBall 0 R') D₂ :=
    ⟨fun x hx ↦ by
      simp only [Ψ, Ψ', Function.comp_apply, hpψ.1 (hκ.bijOn.mapsTo hx), hκκ'.1 hx],
      fun y hy ↦ by
      simp only [Ψ, Ψ', Function.comp_apply, hκκ'.2 (hp'.bijOn.mapsTo hy), hpψ.2 hy]⟩
  have hΨe : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) R', Ψ (e x) = h (Ψ x) := fun x hx ↦ by
    simp only [Ψ, Function.comp_apply]
    by_cases hxR : ‖x‖ ≤ R
    · have hmem' := hbR.mapsTo (mem_closedBall_zero_iff.2 hxR)
      rw [heR (mem_closedBall_zero_iff.2 hxR), hκR x hxR,
        hκR _ (mem_closedBall_zero_iff.1 hmem'),
        hψe x (hball hR1.le (mem_closedBall_zero_iff.2 hxR))]
    · rw [heout x (not_le.1 hxR).le]
      refine ((hout₀ _ (hκ.bijOn.mapsTo hx) (not_le.1 fun hk ↦ hxR ?_)).1).symm
      rw [← hκinv x hx hk]
      exact hk
  set rim := j '' sphere 0 η
  have hDη : IsClosed (j '' closedBall 0 η) := ((isCompact_closedBall _ _).image_of_continuousOn
    (hjc.mono (hball (hηε.trans hε1).le))).isClosed
  have hsplit : D₂ ∪ j '' closedBall 0 η = S := Subset.antisymm
    (union_subset sdiff_subset fun y ⟨x, hx, e⟩ ↦
      e ▸ hjsubS x (closedBall_subset_closedBall hηε.le hx))
    fun y hy ↦ (em (y ∈ j '' ball 0 η)).symm.imp (fun h ↦ ⟨hy, h⟩)
      fun h ↦ image_mono ball_subset_closedBall h
  have hrimΨ : ∀ y ∈ D₂ ∩ j '' closedBall 0 η, ∃ x ∈ closedBall (0 : Fin 2 → ℝ) R',
      R' ≤ ‖x‖ ∧ Ψ x = y := fun y hy ↦ by
    obtain ⟨⟨-, hy₁⟩, x, hx, rfl⟩ := hy
    have hxs : x ∈ sphere (0 : Fin 2 → ℝ) η := mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 fun h ↦
        hy₁ ⟨x, mem_ball_zero_iff.2 h, rfl⟩))
    obtain ⟨z, hz, e⟩ := hψs.bijOn.surjOn (mem_image_of_mem j hxs)
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hz
    obtain ⟨x', hx', rfl⟩ := hκ.bijOn.surjOn (hmem hz.le)
    exact ⟨x', hx', ((hκrim x').1 hz).ge, e⟩
  -- the move of the complementary cell
  set F : E → E := fun y ↦ if y ∈ D₂ then Ψ (T' (e (Ψ' y))) else y
  have hF₀ := hiso.transport hΨ hΨ' hΨinv (f' := F) fun x hx ↦ by
    simp only [F, if_pos (hΨ.bijOn.mapsTo hx), hΨinv.1 hx]
  set A₂ : Set E := Ψ '' (({p₀, q₀} ∪ {x | R' ≤ ‖x‖}) ∩ closedBall 0 R')
  have hrimA : D₂ ∩ j '' closedBall 0 η ⊆ A₂ := fun y hy ↦ by
    obtain ⟨x, hx, hxR, rfl⟩ := hrimΨ y hy
    exact ⟨x, ⟨.inr hxR, hx⟩, rfl⟩
  have hFid : EqOn F id (j '' closedBall 0 η) := fun y hy ↦ by
    by_cases hy₂ : y ∈ D₂
    · exact hF₀.eq_self (hrimA ⟨hy₂, hy⟩) hy₂
    · exact if_neg hy₂
  have hD₂c : IsClosed D₂ := hD₂.isCompact.isClosed
  have hF := hF₀.extend hD₂c hDη hsplit hrimA (eqOn_refl _ _) hFid
  -- what is left
  have hrimT : ∀ y ∈ D₂ ∩ j '' closedBall 0 η, (Ψ ∘ T ∘ Ψ') y = y := fun y hy ↦ by
    obtain ⟨x, hx, hxR, rfl⟩ := hrimΨ y hy
    simp only [Function.comp_apply, hΨinv.1 hx, hTout x hxR]
  obtain ⟨U, hU, hUD, hUid⟩ := IsPiecewiseAffineBijOn.exists_union hD₂c hDη
    (hΨ.comp (hT.comp hΨ')) (.of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id _))
    (fun y hy ↦ hrimT y hy) fun y hy ↦ ⟨y, hy, hrimT y hy⟩
  rw [hsplit] at hU
  have hhUF : EqOn h (U ∘ F) S := fun y hy ↦ by
    rcases hsplit.ge hy with hy₂ | hy₂
    · have hx := hΨ'.bijOn.mapsTo hy₂
      have he' := (bijOn_larger he.bijOn heout hRR').mapsTo hx
      have hFy : F y ∈ D₂ := by
        simp only [F, if_pos hy₂]
        exact hΨ.bijOn.mapsTo (hT'.bijOn.mapsTo he')
      rw [Function.comp_apply, hUD hFy]
      simp only [F, if_pos hy₂, Function.comp_apply]
      rw [hΨinv.1 (hT'.bijOn.mapsTo he'), hTinv.2 he', hΨe _ hx, hΨinv.2 hy₂]
    · simp only [Function.comp_apply, hFid hy₂, id, hUid hy₂]
      obtain ⟨x, hx, rfl⟩ := hy₂
      exact hfix x ((mem_closedBall_zero_iff.1 hx).trans hηε.le)
  have hUψ : ∀ x, ‖x‖ ≤ R → U (ψ x) = ψ x := fun x hx ↦ by
    have hxb : x ∈ plBall 2 := hmem (hx.trans hR1.le)
    have hxR' : x ∈ closedBall (0 : Fin 2 → ℝ) R' :=
      mem_closedBall_zero_iff.2 (hx.trans hRR')
    have e1 : Ψ x = ψ x := by simp only [Ψ, Function.comp_apply, hκR x hx]
    rw [hUD (hψ.bijOn.mapsTo hxb), Function.comp_apply, Function.comp_apply, ← e1,
      hΨinv.1 hxR', hTr x (hx.trans hR1.le)]
  -- the disc about the first point
  set C := S \ ψ '' ball 0 R
  have hC : Ends.IsPLCell 1 C (ψ '' sphere 0 R) := isPLCell_compl hφ hψ sdiff_subset hR0 hR1
  have hrψ : ∀ s ⊆ closedBall (0 : Fin 2 → ℝ) R, j 0 ∉ ψ '' s := fun s hs ⟨x, hx, hx'⟩ ↦
    (hψ.bijOn.mapsTo (hball hR1.le (hs hx))).2 ⟨0, mem_ball_self hη, hx'.symm⟩
  obtain ⟨χ, hχ, hχs, hχ0⟩ := exists_chart_at hC
    ⟨hD (hj.bijOn.mapsTo h0b), hrψ _ ball_subset_closedBall⟩ (hrψ _ sphere_subset_closedBall)
  obtain ⟨χ', hχ', hχinv⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hχ
  have hψsub : ψ '' closedBall 0 R ⊆ S := fun y ⟨x, hx, hx'⟩ ↦
    hx' ▸ (hψ.bijOn.mapsTo (hball hR1.le hx)).1
  have hUC : BijOn U C C := by
    have h1 := image_sdiff_of_bijOn hU.bijOn ((image_mono ball_subset_closedBall).trans hψsub)
    rw [show U '' (ψ '' ball 0 R) = ψ '' ball 0 R by
      rw [image_image]
      exact image_congr fun x hx ↦ hUψ x (mem_ball_zero_iff.1 hx).le] at h1
    have h2 := (hU.bijOn.injOn.mono sdiff_subset).bijOn_image (s := C)
    rwa [h1] at h2
  have hU' : IsPiecewiseAffineBijOn U C C := ⟨hU.isPiecewiseAffineOn.mono sdiff_subset, hUC⟩
  set e' : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ if ‖x‖ ≤ 1 then χ' (U (χ x)) else x
  have he'eq : EqOn e' (χ' ∘ U ∘ χ) (closedBall 0 1) := fun x hx ↦
    if_pos (mem_closedBall_zero_iff.1 hx)
  have he' : IsPiecewiseAffineBijOn e' (closedBall 0 1) (closedBall 0 1) := by
    have := hχ'.comp (hU'.comp hχ)
    rw [plBall_eq_closedBall] at this
    exact this.congr he'eq
  have he'out : ∀ x, 1 ≤ ‖x‖ → e' x = x := fun x hx ↦ by
    simp only [e']
    split_ifs with h1
    · obtain ⟨y, hy, hy'⟩ := hχs.le (mem_image_of_mem χ
        (show x ∈ plSphere 1 by
          rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]; exact le_antisymm h1 hx))
      rw [← hy', hUψ y (mem_sphere_zero_iff_norm.1 hy).le, hy', hχinv.1 (hmem h1)]
    · rfl
  have he'0 : e' 0 = 0 := by
    simp only [e', norm_zero, zero_le_one, if_true, hχ0]
    simp only [hUid ⟨0, mem_closedBall_self hη.le, rfl⟩]
    rw [← hχ0]
    exact hχinv.1 h0b
  obtain ⟨H, hH0, hH1, hHout, hHz, hHfam⟩ := exists_shrinking he' he'out one_pos
  have hu : IsotopicToId (plBall 2) ({0} ∪ {x | 1 ≤ ‖x‖}) e' := by
    rw [plBall_eq_closedBall]
    refine ⟨H, hHfam 1 le_rfl, fun x _ ↦ hH0 x, fun x _ ↦ hH1 x, fun x hx t ht ↦ ?_⟩
    rcases hx.1 with hx' | hx'
    · rw [mem_singleton_iff.1 hx']
      rcases eq_or_ne t 0 with rfl | ht0
      · exact hH0 0
      · rw [hHz t ht0, smul_zero, he'0, smul_zero]
    · exact hHout t ht x hx'
  have hU₀ := hu.transport hχ hχ' hχinv (f' := U) fun x hx ↦ by
    rw [plBall_eq_closedBall] at hx
    rw [he'eq hx]
    exact (hχinv.2 (hUC.mapsTo (hχ.bijOn.mapsTo ((plBall_eq_closedBall 2).ge hx)))).symm
  have hψR : IsClosed (ψ '' closedBall 0 R) := ((isCompact_closedBall _ _).image_of_continuousOn
    (hψ.isPiecewiseAffineOn.1.mono (hball hR1.le))).isClosed
  have hU₁ := hU₀.extend hC.isCompact.isClosed hψR
    (Subset.antisymm (union_subset sdiff_subset hψsub) fun y hy ↦
      (em (y ∈ ψ '' ball 0 R)).symm.imp (fun h ↦ ⟨hy, h⟩)
        fun h ↦ image_mono ball_subset_closedBall h)
    (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hy.2
      obtain ⟨z, hz, hz'⟩ := hχs.ge (mem_image_of_mem ψ (show x ∈ sphere (0 : Fin 2 → ℝ) R from
        mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx)
          (not_lt.1 fun h ↦ hy.1.2 ⟨x, mem_ball_zero_iff.2 h, rfl⟩))))
      refine ⟨z, ⟨.inr ?_, plSphere_subset_plBall 1 hz⟩, hz'⟩
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hz
      exact hz.ge) (eqOn_refl _ _) fun y ⟨x, hx, hx'⟩ ↦ hx' ▸ hUψ x (mem_closedBall_zero_iff.1 hx)
  refine ((hU₁.mono ?_).comp (hF.mono ?_)).congr hhUF
  · rintro a ⟨ha | ha | ha, -⟩
    · exact .inl ⟨0, ⟨.inl rfl, h0b⟩, hχ0.trans ha.symm⟩
    · exact .inr ⟨p₀, mem_closedBall_zero_iff.2 hp₀R, ha ▸ hpψ.2 hpD₂⟩
    · exact .inr ⟨q₀, mem_closedBall_zero_iff.2 hq₀R, (mem_singleton_iff.1 ha).symm ▸ hpψ.2 hqD₂⟩
  · have hΨp : ∀ x, ‖x‖ ≤ R → Ψ x = ψ x := fun x hx ↦ by
      simp only [Ψ, Function.comp_apply, hκR x hx]
    rintro a ⟨ha | ha | ha, -⟩
    · exact .inr ⟨0, mem_closedBall_self hη.le, ha.symm⟩
    · refine .inl ⟨p₀, ⟨.inl (.inl rfl), mem_closedBall_zero_iff.2 (hp₀R.trans hRR')⟩, ?_⟩
      rw [hΨp _ hp₀R, hpψ.2 hpD₂, ha]
    · refine .inl ⟨q₀, ⟨.inl (.inr rfl), mem_closedBall_zero_iff.2 (hq₀R.trans hRR')⟩, ?_⟩
      rw [hΨp _ hq₀R, hpψ.2 hqD₂, mem_singleton_iff.1 ha]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] hφ in
/-- Two more fixed points, beside the marked one. -/
theorem exists_two_fixed {h : E → E} {j : (Fin 2 → ℝ) → E} {D : Set E} (hj : InjOn j (plBall 2))
    (hjD : MapsTo j (plBall 2) D) (hD : D ⊆ S) (hP : ∀ a ∈ P ∩ S, h a = a) (hr : j 0 ∈ P)
    (hcard : P.encard ≤ 3) (hgerm : ∀ᶠ x in 𝓝 0, h (j x) = j x) :
    ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ j 0 ∧ q ≠ j 0 ∧ h p = p ∧ h q = q ∧
      P ∩ S ⊆ {j 0, p, q} := by
  set F : Set E := {y | y ∈ S ∧ y ≠ j 0 ∧ h y = y}
  have hA : (P ∩ S) \ {j 0} ⊆ F := fun a ha ↦ ⟨ha.1.2, ha.2, hP a ha.1⟩
  have hA2 : ((P ∩ S) \ {j 0}).encard ≤ 2 := by
    refine (encard_mono (sdiff_subset_sdiff_left inter_subset_left)).trans ?_
    have h3 := encard_sdiff_singleton_add_one hr
    rw [← h3] at hcard
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hcard
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.1 hgerm
  have hs : ∀ s ∈ Ioo 0 (min ε 1), (fun _ ↦ s : Fin 2 → ℝ) ∈ plBall 2 ∧
      dist (fun _ ↦ s : Fin 2 → ℝ) 0 < ε := fun s hs ↦ by
    have hn : ‖(fun _ ↦ s : Fin 2 → ℝ)‖ = s := by
      rw [pi_norm_const, Real.norm_of_nonneg hs.1.le]
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff, dist_zero_right, hn]
    exact ⟨(hs.2.trans_le (min_le_right _ _)).le, hs.2.trans_le (min_le_left _ _)⟩
  have hF : F.Infinite := by
    refine Infinite.mono ?_ ((Ioo_infinite (lt_min hε one_pos)).image (f := fun s ↦ j fun _ ↦ s) ?_)
    · rintro _ ⟨s, hsI, rfl⟩
      refine ⟨hD (hjD (hs s hsI).1), fun e ↦ hsI.1.ne' ?_, hεg (hs s hsI).2⟩
      exact congrFun (hj (hs s hsI).1 (Ends.zero_mem_plBall_sdiff 1).1 e) 0
    · exact fun s hsI t htI e ↦ congrFun (hj (hs s hsI).1 (hs t htI).1 e) 0
  obtain ⟨T, hAT, hTF, hT⟩ := exists_superset_subset_encard_eq hA hA2 (hF.encard_eq ▸ le_top)
  obtain ⟨p, q, hpq, rfl⟩ := encard_eq_two.1 hT
  obtain ⟨hpS, hpr, hhp⟩ := hTF (mem_insert p {q})
  obtain ⟨hqS, hqr, hhq⟩ := hTF (mem_insert_of_mem p rfl)
  exact ⟨p, q, hpS, hqS, hpq, hpr, hqr, hhp, hhq, fun a ha ↦
    (em (a = j 0)).imp id fun h ↦ hAT ⟨ha, h⟩⟩

/-- A bijection with linear germ of positive determinant is isotopic to the identity. -/
theorem isotopicToId_of_det_pos {h : E → E} (hh : IsPiecewiseAffineBijOn h S S)
    {j : (Fin 2 → ℝ) → E} {D : Set E} (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ S)
    (hout : ∀ a ∈ P, a ∈ D → a = j 0) (hr : j 0 ∈ P) (hcard : P.encard ≤ 3)
    (hP : ∀ a ∈ P ∩ S, h a = a) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : 0 < M.det)
    (hgerm : ∀ᶠ x in 𝓝 0, h (j x) = j (M *ᵥ x)) : IsotopicToId S P h := by
  obtain ⟨h₂, v, hh₂, hh₂P, hv, he, hg⟩ := exists_identity_germ hφ hj hD hh hP hout hM hgerm
  obtain ⟨p, q, hp, hq, hpq, hpr, hqr, hhp, hhq, hsub⟩ :=
    exists_two_fixed hj.bijOn.injOn hj.bijOn.mapsTo hD hh₂P hr hcard hg
  exact (hv.comp ((isotopicToId_of_germ_eq_id hφ hh₂ hj hD hg hp hq hpq hpr hqr hhp hhq).mono
    hsub)).congr he

omit [FiniteDimensional ℝ E] hφ in
/-- Conjugates. -/
theorem IsotopicToId.conj {h g u : E → E} (hh : IsPiecewiseAffineBijOn h S S)
    (hg : IsPiecewiseAffineBijOn g S S) (hinv : InvOn g h S S) (hP : ∀ a ∈ P ∩ S, h a = a)
    (hu : IsotopicToId S P u) : IsotopicToId S P (h ∘ u ∘ g) :=
  (hu.transport hh hg hinv fun x hx ↦ by simp only [Function.comp_apply, hinv.1 hx]).mono
    fun a ha ↦ ⟨a, ha, hP a ha⟩

/-- An isotopy between the factors does not matter. -/
theorem IsotopicToId.comp_comp {H H' w : E → E} (hH : IsPiecewiseAffineBijOn H S S)
    (hP : ∀ a ∈ P ∩ S, H a = a) (hw : IsotopicToId S P w) (h : IsotopicToId S P (H' ∘ H)) :
    IsotopicToId S P (H' ∘ w ∘ H) := by
  obtain ⟨G, hG, hinv⟩ := (isConvexUnion_sphere hφ).exists_inverse hH
  have hGP : ∀ a ∈ P ∩ S, G a = a := fun a ha ↦ by
    have := hinv.1 ha.2
    rwa [hP a ha] at this
  exact (h.comp (IsotopicToId.conj hG hH hinv.symm hGP hw)).congr fun x hx ↦ congrArg H'
    (hinv.2 (hw.isPiecewiseAffineBijOn.bijOn.mapsTo (hH.bijOn.mapsTo hx))).symm

/-- Two classes, when one of the marked points is given. -/
theorem classes_of_mem {h h' : E → E} (hh : IsPiecewiseAffineBijOn h S S)
    (hh' : IsPiecewiseAffineBijOn h' S S) (hcard : P.encard ≤ 3)
    (hP : ∀ a ∈ P ∩ S, h a = a) (hP' : ∀ a ∈ P ∩ S, h' a = a) {r : E} (hr : r ∈ P ∩ S) :
    IsotopicToId S P h ∨ IsotopicToId S P h' ∨ IsotopicToId S P (h' ∘ h) := by
  have hfin : P.Finite := finite_of_encard_le_coe hcard
  obtain ⟨j, D, hj, hDV, rfl⟩ := exists_disc hφ hr.2
    (hfin.subset sdiff_subset).isClosed.isOpen_compl (show r ∈ (P \ {r})ᶜ from fun h ↦ h.2 rfl)
  have hD : D ⊆ S := fun z hz ↦ (hDV hz).1
  have hout : ∀ a ∈ P, a ∈ D → a = j 0 := fun a haP haD ↦
    not_not.1 fun hne ↦ (hDV haD).2 ⟨haP, hne⟩
  obtain ⟨h₁, u, M, hM, hh₁, hh₁P, hu, he, hg⟩ :=
    exists_linear_germ hφ hj hD hh hP (hP _ hr) hout
  obtain ⟨h₁', u', M', hM', hh₁', hh₁'P, hu', he', hg'⟩ :=
    exists_linear_germ hφ hj hD hh' hP' (hP' _ hr) hout
  rcases lt_or_gt_of_ne hM with hneg | hpos
  swap
  · exact .inl (((isotopicToId_of_det_pos hφ hh₁ hj hD hout hr.1 hcard hh₁P hpos hg).comp
      hu).congr he)
  rcases lt_or_gt_of_ne hM' with hneg' | hpos'
  swap
  · exact .inr (.inl (((isotopicToId_of_det_pos hφ hh₁' hj hD hout hr.1 hcard hh₁'P hpos' hg').comp
      hu').congr he'))
  have hg2 : ∀ᶠ x in 𝓝 0, (h₁' ∘ h₁) (j x) = j ((M' * M) *ᵥ x) := by
    have ht : Tendsto (fun x ↦ M *ᵥ x) (𝓝 0) (𝓝 0) :=
      (Continuous.matrix_mulVec continuous_const continuous_id).tendsto' 0 0 (mulVec_zero M)
    filter_upwards [hg, ht.eventually hg'] with x hx hx'
    rw [Function.comp_apply, hx, hx', mulVec_mulVec]
  have hmain := isotopicToId_of_det_pos hφ (hh₁'.comp hh₁) hj hD hout hr.1 hcard
    (fun a ha ↦ by rw [Function.comp_apply, hh₁P a ha, hh₁'P a ha])
    (by rw [det_mul]; exact mul_pos_of_neg_of_neg hneg' hneg) hg2
  refine .inr (.inr (((IsotopicToId.comp_comp hφ hh₁ hh₁P hu' hmain).comp hu).congr fun x hx ↦ ?_))
  rw [Function.comp_apply, he' (hh.bijOn.mapsTo hx), he hx]
  rfl

/-- **At most two classes.**  Of two bijections fixing at most three points, one, the other or
their composite is isotopic to the identity fixing them. -/
theorem isotopicToId_or_isotopicToId_comp {h h' : E → E} (hh : IsPiecewiseAffineBijOn h S S)
    (hh' : IsPiecewiseAffineBijOn h' S S) (hcard : P.encard ≤ 3)
    (hP : ∀ a ∈ P ∩ S, h a = a) (hP' : ∀ a ∈ P ∩ S, h' a = a) :
    IsotopicToId S P h ∨ IsotopicToId S P h' ∨ IsotopicToId S P (h' ∘ h) := by
  rcases (P ∩ S).eq_empty_or_nonempty with hemp | ⟨r, hr⟩
  swap
  · exact classes_of_mem hφ hh hh' hcard hP hP' hr
  set hS := isConvexUnion_sphere hφ
  obtain ⟨r, hr⟩ : S.Nonempty := hφ.bijOn.image_eq ▸
    (show (plSphere 2).Nonempty from ⟨fun _ ↦ 1, fun _ ↦ by simp, 0, by simp⟩).image φ
  have hto : ∀ {f : E → E}, IsotopicToId S ({r} : Set E) f → IsotopicToId S P f := fun hf ↦
    hf.mono (hemp ▸ empty_subset _)
  obtain ⟨u, hu, hur⟩ := exists_carry_to hφ (hh.bijOn.mapsTo hr) hr
  obtain ⟨u', hu', hur'⟩ := exists_carry_to hφ (hh'.bijOn.mapsTo hr) hr
  obtain ⟨v, hv, hvu⟩ := hS.exists_inverse hu.isPiecewiseAffineBijOn
  obtain ⟨v', hv', hvu'⟩ := hS.exists_inverse hu'.isPiecewiseAffineBijOn
  have hto' : ∀ {f : E → E}, IsotopicToId S ∅ f → IsotopicToId S P f := fun hf ↦
    hf.mono hemp.subset
  have hvi := hto' (hu.symm hS hvu.1)
  have hvi' := hto' (hu'.symm hS hvu'.1)
  have hH := hu.isPiecewiseAffineBijOn.comp hh
  have hH' := hu'.isPiecewiseAffineBijOn.comp hh'
  rcases classes_of_mem (P := {r}) hφ hH hH' (by rw [encard_singleton]; norm_num)
      (by rintro a ⟨rfl, -⟩; exact hur) (by rintro a ⟨rfl, -⟩; exact hur') ⟨rfl, hr⟩ with
    h1 | h1 | h1
  · exact .inl ((hvi.comp (hto h1)).congr fun x hx ↦ (hvu.1 (hh.bijOn.mapsTo hx)).symm)
  · exact .inr (.inl ((hvi'.comp (hto h1)).congr fun x hx ↦
      (hvu'.1 (hh'.bijOn.mapsTo hx)).symm))
  · refine .inr (.inr ((hvi'.comp (IsotopicToId.comp_comp hφ hH
      (fun a ha ↦ absurd ha (hemp ▸ notMem_empty a)) hvi (hto h1))).congr fun x hx ↦ ?_))
    simp only [Function.comp_apply]
    rw [hvu.1 (hh.bijOn.mapsTo hx), hvu'.1 (hh'.bijOn.mapsTo (hh.bijOn.mapsTo hx))]

end Canon.MarkedSphere
