/-
The cap at the barycentre of a triangle in a box.
-/
import Canon.Trisection.Proofs.ChainMail.CapReading
import Canon.Trisection.Proofs.ChainMail.CapSector

/-!
# The cap at a triangle

In a small box at the barycentre of a triangle, long along the triangle, the points where the
mean of the three greatest coordinates less the fourth falls short of a third by the scale and
the height is at most a large multiple of the scale form over each angle a disc of orbits, and
these are all such points of the manifold where the triangle leads.

## Main results

* `HandleCalculus.ChainMail.exists_capMap`.
-/

open Set Metric Filter Function Topology AbstractSimplicialComplex
open Canon.CraneYetter (height triangleVector meridian coe_meridian)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}
  {p : Fin 3 → Fin T.numVertices} {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4}

/-- **The cap at a triangle.** -/
theorem exists_capMap [CompactSpace M] (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (hχ : IsTriangleChart T W p q ψ) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀, ∃ s₀ > (0 : ℝ), ∀ s ∈ Ioc 0 s₀,
      ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ F R,
        IsCapMap T W p q ψ (α * s) (β * K * s) (K * s) (1 / 3 - s) κ F R := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_isStarModel hT hW q
  have : Nonempty (Fin T.numVertices) := ⟨p 0⟩
  set τ : ℂ → ℝ := fun v => outsideSize p (Λ (ψ (v, 0))) with hτdef
  set σ : ℂ → ℂ := fun v => triangleVector p (Λ (ψ (v, 0))) with hσdef
  obtain ⟨m, hm, C, hτm, hτC, hσC⟩ := hχ.exists_size_bounds hW hΛ
  have hτh : ∀ (t : ℝ) v, 0 ≤ t → τ (t • v) = t * τ v := fun t v ht => by
    simp only [τ]
    rw [show (t • v, (0 : ℂ)) = t • ((v, 0) : ℂ × ℂ) by simp, map_smul, hΛ.map_smul ht,
      outsideSize_smul ht]
  have hσ0 : σ 0 = 0 := by
    simp only [σ, show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, map_zero, hΛ.map_zero]
    exact Canon.CraneYetter.triangleVector_eq_zero_iff.2 ⟨rfl, rfl⟩
  obtain ⟨α, hα, β, hβ, lo, ⟨hlo, hlo4⟩, ε, hε, K₁, hK₁, hβlo, hrange, hroot⟩ :=
    exists_capRoot hm hτh hτm hτC hσ0 hσC continuous_triangleGauge
      (fun t z ht => triangleGauge_smul t z ht) triangleGauge_mem
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hτC 1 0)
    simpa using this
  -- a bound of the shift for all sectors
  have hsec : ∀ o : Finset (Fin T.numVertices) × Fin T.numVertices × Fin T.numVertices,
      ∃ t : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ),
        0 < planeForm W q ψ o.1 o.2.1 1 * planeForm W q ψ o.1 o.2.2 Complex.I -
            planeForm W q ψ o.1 o.2.1 Complex.I * planeForm W q ψ o.1 o.2.2 1 →
          (∀ z : ℂ, ‖z‖ ≤ e → 0 ≤ planeForm W q ψ o.1 o.2.1 ((Circle.exp t : ℂ) - z) ∧
            0 ≤ planeForm W q ψ o.1 o.2.2 ((Circle.exp t : ℂ) - z)) ∧
          ∀ y : ℝ → ℂ, Continuous y → (∀ u, ‖y u‖ ≤ e) → ∃ t₀ t₁, t₀ < t ∧ t < t₁ ∧
            t₁ < t₀ + 2 * Real.pi ∧
            (∀ u ∈ Icc t₀ t₁, 0 ≤ planeForm W q ψ o.1 o.2.1 ((Circle.exp u : ℂ) - y u) ∧
              0 ≤ planeForm W q ψ o.1 o.2.2 ((Circle.exp u : ℂ) - y u)) ∧
            planeForm W q ψ o.1 o.2.2 ((Circle.exp t₀ : ℂ) - y t₀) = 0 ∧
            planeForm W q ψ o.1 o.2.1 ((Circle.exp t₁ : ℂ) - y t₁) = 0 := fun o => by
    by_cases hd : 0 < planeForm W q ψ o.1 o.2.1 1 * planeForm W q ψ o.1 o.2.2 Complex.I -
        planeForm W q ψ o.1 o.2.1 Complex.I * planeForm W q ψ o.1 o.2.2 1
    · obtain ⟨t, ht⟩ := exists_sector _ _ hd
      exact ⟨t, ht.mono fun e he _ => he⟩
    · exact ⟨0, Eventually.of_forall fun e h => absurd h hd⟩
  choose tsec htsec using hsec
  obtain ⟨e₀, hsec₀, he₀⟩ := ((eventually_all.2 htsec).and self_mem_nhdsWithin).exists
  replace he₀ : 0 < e₀ := he₀
  set ε₁ := min ε (min 1 (e₀ * (α * lo)))
  have hε₁ : 0 < ε₁ := lt_min hε (lt_min one_pos (mul_pos he₀ (mul_pos hα hlo)))
  have hε₁1 : ε₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨α, hα, β, hβ, max K₁ (C / m + 1), lt_max_of_lt_left (by linarith), fun K hK => ?_⟩
  have hKp : 0 < K := by linarith [le_max_left K₁ (C / m + 1)]
  have hKC : C / m + 1 ≤ K := (le_max_right _ _).trans hK
  set b := β * K
  -- the scales
  set cψ := ‖(ψ.symm : E4 →L[ℝ] ℂ × ℂ)‖ * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖
  set B := 1 / m + C / m + K
  set A := α + b / lo
  have hb : 0 < b := mul_pos hβ hKp
  have hA : 0 < A := by positivity
  obtain ⟨η, hη, hηA, hηB, hη1⟩ : ∃ η > (0 : ℝ), cψ * η * A ≤ ε₁ ∧ cψ * η * (2 * B) ≤ ε₁ ∧
      cψ * η ≤ 1 / 2 := by
    have hD : 0 < (cψ + 1) * (A + 2 * B + 2) := by positivity
    refine ⟨ε₁ / ((cψ + 1) * (A + 2 * B + 2)), div_pos hε₁ hD, ?_, ?_, ?_⟩ <;>
      rw [mul_div_assoc'] <;> try rw [div_mul_eq_mul_div]
    all_goals rw [div_le_iff₀ hD]
    · nlinarith [mul_le_mul_of_nonneg_left (show cψ * A ≤ (cψ + 1) * (A + 2 * B + 2) from
        mul_le_mul (by linarith) (by linarith [show 0 ≤ B by positivity]) hA.le (by positivity))
        hε₁.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show cψ * (2 * B) ≤ (cψ + 1) * (A + 2 * B + 2) from
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) hε₁.le]
    · have h2 : cψ * 2 ≤ (cψ + 1) * (A + 2 * B + 2) :=
        mul_le_mul (by linarith) (by linarith [show 0 ≤ B by positivity]) (by norm_num)
          (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hε₁1 (show (0 : ℝ) ≤ cψ by positivity)]
  obtain ⟨r, hr, f₀, htarget, hf₀0, hflip, hcoord⟩ := hΛ.approx η hη
  set φ := extChartAt (𝓡 4) q with hφ
  set u₀ := φ q with hu₀
  set a₀ := coord T q with ha₀
  -- near coordinates mean near points
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > (0 : ℝ), ∀ y, ‖coord T y - a₀‖ < δ →
      y ∈ φ.source ∧ φ y ∈ closedBall u₀ r := by
    have hV : {y | y ∈ φ.source ∧ φ y ∈ closedBall u₀ r} ∈ 𝓝 q :=
      inter_mem (extChartAt_source_mem_nhds (I := 𝓡 4) q)
        ((continuousAt_extChartAt (I := 𝓡 4) q).preimage_mem_nhds (closedBall_mem_nhds _ hr))
    rw [((continuous_coord T).isClosedEmbedding (injective_coord T)).isInducing.nhds_eq_comap]
      at hV
    obtain ⟨U, hU, hUV⟩ := mem_comap.1 hV
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨δ, hδ, fun y hy => hUV (hδU (by rw [mem_ball, dist_eq_norm]; exact hy))⟩
  obtain ⟨CΛ, hCΛ, hΛlip⟩ := hΛ.lipschitz
  set nψ := ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖
  obtain ⟨s₀, hs₀, hs₀r, hs₀l, hs₀δ⟩ : ∃ s₀ > (0 : ℝ), nψ * (s₀ * A) ≤ r ∧
      s₀ * (CΛ * (nψ * (A + 1))) < 1 / 6 ∧ 3 * (s₀ + K * s₀) < δ := by
    refine ⟨min (r / (nψ * A + 1)) (min (1 / (7 * (CΛ * (nψ * (A + 1)) + 1)))
      (δ / (4 * (1 + K)))), by positivity, ?_, ?_, ?_⟩
    · calc nψ * (_ * A) ≤ nψ * (r / (nψ * A + 1) * A) := by gcongr; exact min_le_left _ _
        _ ≤ r := by
          rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [show 0 ≤ CΛ * (nψ * (A + 1)) by positivity]
    · set S := min (r / (nψ * A + 1)) (min (1 / (7 * (CΛ * (nψ * (A + 1)) + 1)))
        (δ / (4 * (1 + K))))
      have h : S * (4 * (1 + K)) ≤ δ :=
        (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith
  refine ⟨s₀, hs₀, fun s ⟨hs, hss⟩ => ?_⟩
  set f := boxShift ψ f₀ u₀ α b s with hf
  have hsr : nψ * (s * A) ≤ r :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hss hA.le) (norm_nonneg _)).trans hs₀r
  have hsh : IsSmallShift lo ε₁ f := isSmallShift_of_lipschitz hα.le hb.le hlo hs hη.le hf₀0 hflip
    hsr (le_of_eq_of_le (by ring) hηA)
  have hread : IsBoxReading T p q ψ Λ α b s lo f := isBoxReading hχ hΛ hcoord hΛlip hCΛ.le hα.le
    hb.le hlo hs hsr ((mul_le_mul_of_nonneg_right hss (by positivity)).trans_lt hs₀l)
    (hsh.mono hε₁1)
  obtain ⟨hlow, ρ₁, hρ₁c, hρ₁, κ₀, hκ₀, hF⟩ :=
    hroot K ((le_max_left _ _).trans hK) f (hsh.mono (min_le_left _ _))
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨F, hFc, hFi, hFr, hFim, hFb, hFl⟩ := hF κ hκ
  set P := capReading α b f with hP
  set pt := boxPoint q ψ α b s with hpt
  have hfun : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ x : ℂ, ‖x‖ ≤ lo →
      topMean (coord T (pt θ ρ x)) = 1 / 3 - s * τ (P θ ρ x).1 ∧
      height (coord T (pt θ ρ x)) = K * s * triangleGauge (capValue σ α β K f θ ρ x) ∧
      triangleVector p (coord T (pt θ ρ x)) = (K * s) • capValue σ α β K f θ ρ x := by
    intro θ ρ hρ x hx
    have e := hread.coord_eq θ ρ hρ x hx
    have hlead := hread.lead θ ρ hρ x hx
    obtain ⟨h1, h2, h3⟩ := hχ.functions_eq hW hΛ hs.le e hlead
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, capValue, triangleGauge_smul _ _ (inv_nonneg.2 hKp.le), ← mul_assoc,
        mul_comm K s, mul_assoc s K, mul_inv_cancel₀ hKp.ne', mul_one]
    · rw [h3, capValue, smul_smul, mul_comm K s, mul_assoc, mul_inv_cancel₀ hKp.ne', mul_one]
  have hFlo : ∀ z : Circle × ℂ, ‖z.2‖ ≤ 1 →
      ‖F z‖ ≤ lo ∧ triangleGauge (capValue σ α β K f z.1 (ρ₁ (z.1, F z)) (F z)) ≤ 1 :=
    fun z hz => by
    have h := (hFim z.1).subset ⟨z.2, mem_closedBall_zero_iff.2 hz, rfl⟩
    exact ⟨mem_closedBall_zero_iff.1 h.1, h.2⟩
  set R : Circle × ℂ → ℝ := fun z => ρ₁ (z.1, F z)
  have hcap : ∀ z, capPoint (triangleBox q ψ (α * s) (b * s)) F R z = pt z.1 (R z) (F z) :=
    fun z => rfl
  have hKs : 0 < K * s := mul_pos hKp hs
  refine ⟨F, R,
    { continuousOn := hFc, injOn := hFi, linear := hFr, inside := fun z hz => ?_,
      mem_cap := fun z hz => ?_, height_lt := fun z hz => ?_, boundary := fun z hz => ?_,
      exists_eq := fun y hy1 hy2 hy3 => ?_, low := fun θ => ?_,
      sector := fun j va vb hj hq ha hb' hap hbp hdet => ?_ }⟩
  · obtain ⟨hl, -⟩ := hFlo z hz
    obtain ⟨hρ, -⟩ := hρ₁ (z.1, F z) hl
    exact ⟨by linarith, ⟨hlo.trans_le hρ.1, by linarith [hρ.2]⟩,
      by linarith [show lo ≤ R z from hρ.1]⟩
  · obtain ⟨hl, hg⟩ := hFlo z hz
    obtain ⟨hρ, hρe, -⟩ := hρ₁ (z.1, F z) hl
    obtain ⟨h1, h2, -⟩ := hfun z.1 (R z) hρ (F z) hl
    rw [hcap]
    refine ⟨?_, ?_, hread.lead z.1 (R z) hρ (F z) hl⟩
    · rw [h1, show τ (P z.1 (R z) (F z)).1 = 1 from hρe, mul_one]
    · rw [h2]
      exact mul_le_of_le_one_right hKs.le hg
  · obtain ⟨hl, -⟩ := hFlo z hz.le
    obtain ⟨hρ, -⟩ := hρ₁ (z.1, F z) hl
    rw [hcap, (hfun z.1 (R z) hρ (F z) hl).2.1]
    exact mul_lt_of_lt_one_right hKs (hFl z.1 z.2 hz)
  · obtain ⟨hl, -⟩ := hFlo z hz.le
    obtain ⟨hρ, -⟩ := hρ₁ (z.1, F z) hl
    obtain ⟨-, h2, h3⟩ := hfun z.1 (R z) hρ (F z) hl
    have hg := hFb z.1 z.2 hz
    rw [show capValue σ α β K f z.1 (R z) (F z) = (triangleGauge z.2)⁻¹ • z.2 from hg] at h2 h3
    have hH : 0 < triangleGauge z.2 := lt_of_lt_of_le (by rw [hz]; exact one_pos)
      (triangleGauge_mem z.2).1
    rw [triangleGauge_smul _ _ (inv_nonneg.2 hH.le), inv_mul_cancel₀ hH.ne', mul_one] at h2
    rw [smul_smul] at h3
    have hc : 0 < K * s * (triangleGauge z.2)⁻¹ := by positivity
    have hz0 : z.2 ≠ 0 := fun h => by simp [h] at hz
    rw [hcap]
    refine ⟨h2, ?_⟩
    rw [coe_meridian (by rw [h3]; exact smul_ne_zero hc.ne' hz0), h3, norm_smul, hz, mul_one,
      Real.norm_of_nonneg hc.le, Complex.real_smul, mul_div_cancel_left₀ _ (by
        simpa using hc.ne')]
  · -- every point of the cap
    have hx : coord T y ∈ stdSimplex ℝ (Fin T.numVertices) := coord_mem_stdSimplex T y
    have hsz : outsideSize p (coord T y) = s := by
      have := topMean_eq_sub_outsideSize hχ.injective hΛ.four_le_card hy3 hx
      linarith
    have hgz : ‖triangleVector p (coord T y)‖ ≤ K * s := by
      refine (triangleGauge_mem _).1.trans ?_
      rwa [← height_eq_triangleGauge hχ.injective hΛ.four_le_card hy3]
    obtain ⟨hys, hyb⟩ := hnear y ((norm_sub_le_of_outsideSize hχ.injective hx hχ.coord_apply
      hχ.coord_eq_zero hsz hgz).trans_lt (lt_of_le_of_lt (by
        linarith [mul_le_mul_of_nonneg_left hss hKp.le]) hs₀δ))
    obtain ⟨θ, ρ, hρ, x, hxn, hτ1, hg, hyp⟩ := exists_eq_boxPoint hW hχ hΛ hm hC hτm hσC hσ0 hα
      hlo hb rfl hβlo hKp hKC (min_le_left _ _) hε₁1 hrange hr hη.le hf₀0 hflip hcoord hηB hη1 hs
      hys hyb hy1 hy2 hy3
    have hρe : ρ₁ (θ, x) = ρ := ((hρ₁ (θ, x) hxn).2.2 ρ hρ hτ1).symm
    obtain ⟨w, hwb, hwx⟩ := (hFim θ).superset ⟨mem_closedBall_zero_iff.2 hxn,
      show triangleGauge (capValue σ α β K f θ (ρ₁ (θ, x)) x) ≤ 1 by rw [hρe]; exact hg⟩
    refine ⟨(θ, w), mem_closedBall_zero_iff.1 hwb, ?_⟩
    rw [hcap]
    show pt θ (ρ₁ (θ, F (θ, w))) (F (θ, w)) = y
    rw [show F (θ, w) = x from hwx, hρe]
    exact hyp
  · -- the middle
    have h0 : ‖(0 : ℂ)‖ ≤ lo := by simpa using hlo.le
    obtain ⟨hl1, hl2⟩ := hlow θ
    obtain ⟨h1, h2, -⟩ := hfun θ 1 ⟨by linarith, le_rfl⟩ 0 h0
    refine ⟨1, ⟨one_pos, one_lt_two⟩, ?_⟩
    simp only [hpt, boxPoint, inv_one, one_smul] at h1 h2 ⊢
    refine max_lt (sub_neg.2 ?_) (sub_neg.2 ?_)
    · rw [h2]
      exact mul_lt_of_lt_one_right hKs hl2
    · rw [h1]
      linarith [lt_mul_of_one_lt_right hs (show 1 < τ (P θ 1 0).1 from hl1)]
  · -- the sectors
    have hne : va ≠ vb := fun h => by
      rw [h] at hdet
      linarith
    obtain ⟨hpoint, hpath⟩ := hsec₀ (j, va, vb) hdet
    set t := tsec (j, va, vb)
    obtain ⟨t₀, t₁, h⟩ := hread.exists_sector hW hχ hΛ hsh hα hlo he₀
      ((min_le_right _ _).trans (min_le_right _ _)) hj hq ha hb' hap hbp hne hpoint hpath hFc
      (hρ₁c.comp (continuousOn_fst.prodMk hFc) fun z hz => (hFlo z hz).1)
      fun z hz => ⟨(hFlo z hz).1, (hρ₁ (z.1, F z) (hFlo z hz).1).1⟩
    exact ⟨t, t₀, t₁, h⟩

end HandleCalculus.ChainMail

end
