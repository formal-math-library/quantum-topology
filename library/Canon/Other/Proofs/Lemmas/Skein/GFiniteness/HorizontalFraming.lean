import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.LevelShift

/-!
# Horizontal framings over a short interval of levels

Along finitely many straight lines parallel to the first axis of space, vectors that are nowhere
over the second plane axis are made multiples of the first plane axis by a motion that fixes the
lines: it slides points across the first plane axis with small steps. Together with the
straightening this carries framed graphs across a level to straight lines framed horizontally.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Level

section Slide

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Displacements in the kernel of a functional, scaled by small functions of it, form a family of
injective immersions. -/
lemma exists_slide {ι : Type*} [Fintype ι] (ℓ : V →L[ℝ] ℝ) {X : ι → V → V}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hsupp : ∀ i, HasCompactSupport (X i))
    (hℓ : ∀ i x, ℓ (X i x) = 0) :
    ∃ η > (0 : ℝ), ∀ ψ : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) → (∀ i u, |ψ i u| ≤ η) →
      ∃ g : ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × V => g p.1 p.2) ∧
        (∀ s x, (∀ i, X i x = 0 ∨ ψ i (ℓ x) = 0) → g s x = x) ∧ (∀ x, g 0 x = x) ∧
        (∀ s, Injective (g s)) ∧ (∀ s x, Injective (fderiv ℝ (g s) x)) ∧
        ∀ x, g 1 x = x + ∑ i, ψ i (ℓ x) • X i x := by
  choose C hC using fun i => ((hX i).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hsupp i).fderiv ℝ)
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨1 / (2 * ((∑ i, C i) + 1)), by positivity, fun ψ hψ hψη => ?_⟩
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ s, |τ s| ≤ 1 := fun s => abs_le.2
    ⟨by linarith [Real.smoothTransition.nonneg s], Real.smoothTransition.le_one s⟩
  have hhalf : ∀ (s : ℝ) (a : ℝ) (w : ι → V) (v : V), (∀ i, ‖w i‖ ≤ C i * ‖v‖) →
      ‖τ s • ∑ i, ψ i a • w i‖ ≤ 1 / 2 * ‖v‖ := fun s a w v hw => by
    have h1 : ‖∑ i, ψ i a • w i‖ ≤ 1 / (2 * ((∑ i, C i) + 1)) * ((∑ i, C i) * ‖v‖) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hψη i a) (hw i) (norm_nonneg _) (by positivity)
    have h2 : 1 / (2 * ((∑ i, C i) + 1)) * (∑ i, C i) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    calc |τ s| * ‖∑ i, ψ i a • w i‖ ≤ 1 * ‖∑ i, ψ i a • w i‖ :=
          mul_le_mul_of_nonneg_right (hτ s) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1.trans (by rw [← mul_assoc]; gcongr)
  refine ⟨fun s x => x + τ s • ∑ i, ψ i (ℓ x) • X i x, ?_, fun s x hx => ?_,
    fun x => by simp [τ], fun s x y hxy => ?_, fun s x => ?_, fun x => by simp [τ]⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (ContDiff.sum fun i _ => ((hψ i).comp (ℓ.contDiff.comp contDiff_snd)).smul
        ((hX i).comp contDiff_snd)))
  · show x + τ s • ∑ i, ψ i (ℓ x) • X i x = x
    rw [Finset.sum_eq_zero fun i _ => ?_, smul_zero, add_zero]
    rcases hx i with h | h <;> simp [h]
  · have hl : ℓ x = ℓ y := by
      have := congrArg ℓ hxy
      simpa [hℓ] using this
    have he : x - y = -(τ s • ∑ i, ψ i (ℓ x) • (X i x - X i y)) := by
      have h : x + τ s • ∑ i, ψ i (ℓ x) • X i x = y + τ s • ∑ i, ψ i (ℓ x) • X i y := by
        simpa only [hl] using hxy
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
    have hle := hhalf s (ℓ x) (fun i => X i x - X i y) (x - y) fun i =>
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hX i).differentiable (by simp) z) (fun z _ => hC i z) (mem_univ y) (mem_univ x)
    have h0 : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
      conv_lhs => rw [he, norm_neg]
      exact hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hd : ∀ i, HasFDerivAt (fun x => ψ i (ℓ x) • X i x) (ψ i (ℓ x) • fderiv ℝ (X i) x +
        (deriv (ψ i) (ℓ x) • ℓ).smulRight (X i x)) x := fun i =>
      ((((hψ i).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x ℓ.hasFDerivAt).smul
        ((hX i).differentiable (by simp) x).hasFDerivAt
    have hF := (hasFDerivAt_id x).add ((HasFDerivAt.fun_sum (u := Finset.univ)
      fun i _ => hd i).const_smul (τ s))
    rw [show fderiv ℝ (fun x => x + τ s • ∑ i, ψ i (ℓ x) • X i x) x = _ from hF.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hker : ∀ i, ℓ (fderiv ℝ (X i) x v) = 0 := fun i => by
      have h := (ℓ.hasFDerivAt.comp x ((hX i).differentiable (by simp) x).hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (.of_forall (hℓ i)))
      exact DFunLike.congr_fun h v
    have hv0 : ℓ v = 0 := by
      have := congrArg ℓ hv
      simpa [hℓ, hker] using this
    simp only [add_apply, smul_apply,
      sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      hv0, smul_zero, zero_smul, add_zero] at hv
    have hle := hhalf s (ℓ x) (fun i => fderiv ℝ (X i) x v) v fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC i x) (norm_nonneg _))
    rw [eq_neg_of_add_eq_zero_right hv, norm_neg] at hle
    exact norm_le_zero_iff.1 (by linarith)

end Slide

/-- Vectors along straight lines across a level that nowhere lie over the second plane axis are
made multiples of the first plane axis by a motion fixing the lines, supported near them over the
levels at distance less than `2 δ`. -/
theorem exists_horizontal {ι : Type*} [Finite ι] {t δ : ℝ} (hδ : 0 < δ) {b : ι → Plane}
    (hb : Injective b) (hbS : ∀ i, b i ∈ square) {f : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {δ₀ : ℝ} (hδ₀ : 2 * δ < δ₀) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioo (t - δ₀) (t + δ₀)))
    (hf1 : ∀ i, ∀ r ∈ Ioo (t - δ₀) (t + δ₀), f i r 1 ≠ 0) :
    ∃ (g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D : Set Plane),
      IsCompact D ∧ D ⊆ square ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2) ∧
      (∀ s x, x ∉ columns (t - 2 * δ) (t + 2 * δ) D → g s x = x) ∧ (∀ x, g 0 x = x) ∧
      (∀ s, Injective (g s)) ∧ (∀ s x, Injective (fderiv ℝ (g s) x)) ∧
      ∀ i, (∀ r, g 1 (join r (b i)) = join r (b i)) ∧
        ∀ r, |r - t| ≤ δ → fderiv ℝ (g 1) (join r (b i)) (f i r) = !₂[0, f i r 1, 0] := by
  classical
  have := Fintype.ofFinite ι
  have hsq : IsOpen square := by
    simp only [square, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  -- separate discs in the square
  obtain ⟨η, hη, hsep, hball⟩ : ∃ η > 0, (∀ i j, i ≠ j → 2 * η < dist (b i) (b j)) ∧
      ∀ i, closedBall (b i) (2 * η) ⊆ square := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → 2 * η < dist (b i) (b j) :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact .of_forall fun η h => absurd hij h
        · filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show (2 : ℝ) * 0 < dist (b i) (b j) by
              simpa using hb.ne hij))] with η h _
          exact h
    have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, closedBall (b i) (2 * η) ⊆ square :=
      eventually_all.2 fun i => by
        obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hsq _ (hbS i)
        filter_upwards [Iio_mem_nhds (show (0 : ℝ) < e / 4 by positivity)] with η h
        exact (closedBall_subset_ball (by rw [mem_Iio] at h; linarith)).trans hs
    obtain ⟨η, hη0, hη⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      (h1.and h2)).and self_mem_nhdsWithin).exists
    exact ⟨η, hη, hη0.1, hη0.2⟩
  let χ : ∀ i, ContDiffBump (b i) := fun i => ⟨η, 2 * η, hη, by linarith⟩
  let τ : ContDiffBump t := ⟨δ, 2 * δ, hδ, by linarith⟩
  set C : ι → ℝ → EuclideanSpace ℝ (Fin 3) := fun i r =>
    !₂[τ r * (-(f i r 0) / f i r 1), 0, τ r * (-(f i r 2) / f i r 1)]
  have hCs : ∀ i, ContDiff ℝ ∞ (C i) := fun i => by
    have hq : ∀ k, ContDiff ℝ ∞ fun r => τ r * (-(f i r k) / f i r 1) := fun k =>
      contDiff_iff_contDiffAt.2 fun r => by
        by_cases hr : r ∈ Ioo (t - δ₀) (t + δ₀)
        · have hfk : ∀ j, ContDiffAt ℝ ∞ (fun r => f i r j) r := fun j =>
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp r
              ((hf i).contDiffAt (isOpen_Ioo.mem_nhds hr))
          exact τ.contDiff.contDiffAt.mul ((hfk k).neg.div (hfk 1) (hf1 i r hr))
        · have hd : 2 * δ < dist r t := by
            rw [Real.dist_eq]
            by_contra h
            obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 h)
            exact hr ⟨by linarith, by linarith⟩
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(continuous_id.dist continuous_const).continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds hd)] with y hy
          simp [τ.zero_of_le_dist (show τ.rOut ≤ dist y t from le_of_lt hy)]
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · simpa [C] using hq 0
    · simpa [C] using (contDiff_const (c := (0 : ℝ)))
    · simpa [C] using hq 2
  set X : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i x =>
    χ i (across x) • C i (x 0) with hXdef
  have hXs : ∀ i, ContDiff ℝ ∞ (X i) := fun i =>
    ((χ i).contDiff.comp across.contDiff).smul
      ((hCs i).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  set D : Set Plane := ⋃ i, closedBall (b i) (2 * η)
  have hXzero : ∀ i x, x ∉ columns (t - 2 * δ) (t + 2 * δ) D → X i x = 0 := fun i x hx => by
    rw [mem_columns, not_and] at hx
    by_cases hq : across x ∈ closedBall (b i) (2 * η)
    · have h0 : x 0 ∉ Icc (t - 2 * δ) (t + 2 * δ) := fun h =>
        hx h (mem_iUnion.2 ⟨i, hq⟩)
      have : τ (x 0) = 0 := by
        refine τ.zero_of_le_dist ?_
        show 2 * δ ≤ dist (x 0) t
        by_contra h
        rw [not_le, Real.dist_eq, abs_lt] at h
        exact h0 ⟨by linarith, by linarith⟩
      ext k; fin_cases k <;> simp [hXdef, C, this]
    · rw [mem_closedBall, not_le] at hq
      simp [hXdef, (χ i).zero_of_le_dist (show (χ i).rOut ≤ _ from hq.le)]
  have hD : IsCompact D := isCompact_iUnion fun i => isCompact_closedBall _ _
  obtain ⟨e, he, hslide⟩ := exists_slide (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) hXs
    (fun i => HasCompactSupport.intro (isCompact_columns _ _ hD) (hXzero i))
    (fun i x => by simp [hXdef, C])
  -- the small functions
  let κ : ContDiffBump (0 : ℝ) := ⟨e / 2, e, half_pos he, half_lt_self he⟩
  set ψ : ι → ℝ → ℝ := fun i u => κ (u - b i 0) * (u - b i 0) with hψdef
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i =>
    (κ.contDiff.comp (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)
  have hψe : ∀ i u, |ψ i u| ≤ e := fun i u => by
    rw [hψdef, abs_mul, abs_of_nonneg κ.nonneg]
    rcases le_or_gt e |u - b i 0| with h | h
    · rw [κ.zero_of_le_dist (show κ.rOut ≤ dist (u - b i 0) 0 by simpa [Real.dist_eq] using h)]
      simp [he.le]
    · exact (mul_le_mul_of_nonneg_right κ.le_one (abs_nonneg _)).trans (by linarith)
  obtain ⟨g, hg, hgfix, hg0, hgi, hgd, hg1⟩ := hslide ψ hψ hψe
  have hoff : ∀ i j, j ≠ i → ∀ r, ∀ᶠ y in 𝓝 (join r (b i)), X j y = 0 := fun i j hji r => by
    have hd : 2 * η < dist (across (join r (b i))) (b j) := by
      rw [across_join]; exact hsep i j hji.symm
    filter_upwards [(across.continuous.dist continuous_const).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hd)] with y hy
    simp [hXdef, (χ j).zero_of_le_dist (show (χ j).rOut ≤ _ from le_of_lt hy)]
  refine ⟨g, D, hD, iUnion_subset hball, hg,
    fun s x hx => hgfix s x fun i => .inl (hXzero i x hx), hg0, hgi, hgd,
    fun i => ⟨fun r => ?_, fun r hr => ?_⟩⟩
  · refine hgfix 1 _ fun j => ?_
    by_cases hji : j = i
    · exact .inr (by simp [hψdef, hji, join])
    · exact .inl (hoff i j hji r).self_of_nhds
  set x₀ := join r (b i)
  have hfd : HasFDerivAt (g 1) (ContinuousLinearMap.id ℝ _ +
      (deriv (ψ i) (x₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (X i x₀)) x₀ := by
    have h := ((((hψ i).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x₀
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt).smul
      ((hXs i).differentiable (by simp) x₀).hasFDerivAt
    have hz : ψ i (x₀ 1) = 0 := by simp [hψdef, x₀, join]
    simp only [PiLp.proj_apply, comp_apply, hz, zero_smul, zero_add] at h
    refine ((hasFDerivAt_id x₀).add h).congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.2 fun j : ι => (show ∀ᶠ y in 𝓝 x₀, j ≠ i → X j y = 0 from
      if hji : j = i then .of_forall fun y h => absurd hji h
      else (hoff i j hji r).mono fun y hy _ => hy)] with y hy
    rw [hg1, Finset.sum_eq_single i (fun j _ hj => by rw [hy j hj, smul_zero]) (by simp)]
    simp
  have hχ : χ i (across x₀) = 1 := by
    rw [show across x₀ = b i from across_join r (b i)]
    exact (χ i).one_of_mem_closedBall (mem_closedBall_self hη.le)
  have hτ : τ r = 1 := τ.one_of_mem_closedBall
    (by rw [mem_closedBall, Real.dist_eq]; exact hr)
  have hψ' : deriv (ψ i) (b i 0) = 1 := by
    have h : ψ i =ᶠ[𝓝 (b i 0)] fun u => u - b i 0 := by
      filter_upwards [closedBall_mem_nhds (b i 0) (half_pos he)] with u hu
      simp [hψdef, κ.one_of_mem_closedBall (show u - b i 0 ∈ closedBall (0 : ℝ) (e / 2) by
        simpa [mem_closedBall, Real.dist_eq] using hu)]
    rw [h.deriv_eq]
    simp
  have hne : f i r 1 ≠ 0 := hf1 i r ⟨by linarith [(abs_le.1 hr).1], by linarith [(abs_le.1 hr).2]⟩
  rw [hfd.fderiv]
  ext k
  have h₀ : x₀ 0 = r := by simp [x₀, join]
  have h₁ : x₀ 1 = b i 0 := by simp [x₀, join]
  fin_cases k <;> simp [hXdef, C, hχ, hτ, hψ', h₀, h₁] <;> field_simp <;> simp

/-- Framed graphs across a level are carried by a motion to straight lines through given points of
the square, framed by multiples of the first plane axis of prescribed signs; points that come to
the levels at distance at most `δ` come from those at distance at most `2 δ`, where the graphs
are already straight. -/
theorem exists_framed_straightening {ι : Type*} [Finite ι] {t δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {c : ι → ℝ → Plane} (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Ioo (t - δ₀) (t + δ₀)))
    (hcinj : Injective fun i => c i t) (hcS : ∀ i, c i t ∈ square) {b : ι → Plane}
    (hb : Injective b) (hbS : ∀ i, b i ∈ square) {F : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hFs : ∀ i, ContDiffOn ℝ ∞ (F i) (Ioo (t - δ₀) (t + δ₀)))
    (hF : ∀ i, LinearIndependent ℝ ![join 1 (deriv (c i) t), F i t])
    {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ (g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D : Set Plane) (δ : ℝ),
      0 < δ ∧ 2 * δ < δ₀ ∧ IsCompact D ∧ D ⊆ square ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2) ∧
      (∀ s x, x ∉ columns (t - δ₀) (t + δ₀) D → g s x = x) ∧ (∀ x, g 0 x = x) ∧
      (∀ s, Injective (g s)) ∧ (∀ s x, Injective (fderiv ℝ (g s) x)) ∧
      (∀ x, |g 1 x 0 - t| ≤ δ → |x 0 - t| ≤ 2 * δ) ∧
      ∀ i, (∀ r, |r - t| ≤ 2 * δ → g 1 (join r (c i r)) = join r (b i)) ∧
        ∀ r, |r - t| ≤ δ → ∃ a : ℝ, 0 < σ i * a ∧
          fderiv ℝ (g 1) (join r (c i r)) (F i r) = !₂[0, a, 0] := by
  obtain ⟨G, D₁, δ₁, hδ₁, hδ₁', hD₁, hD₁S, hGs, hGC, hG0, hGi, hGd, hGlev, hG⟩ :=
    exists_straightening hδ₀ hc hcinj hcS hb hbS hF hσ
  have hG1 : ContDiff ℝ ∞ (G 1) := hGs.comp (contDiff_const.prodMk contDiff_id)
  set f : ι → ℝ → EuclideanSpace ℝ (Fin 3) := fun i r =>
    fderiv ℝ (G 1) (join r (c i r)) (F i r) with hfdef
  have hfs : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioo (t - δ₀) (t + δ₀)) := fun i =>
    ((hG1.fderiv_right (by simp)).comp_contDiffOn
      (contDiff_join.comp_contDiffOn (contDiffOn_id.prodMk (hc i)))).clm_apply (hFs i)
  -- near the level the first plane coordinates keep their signs
  obtain ⟨δ₂, hδ₂, hsign⟩ : ∃ δ₂ > 0, ∀ i, ∀ r, |r - t| < δ₂ → 0 < σ i * f i r 1 := by
    have hev : ∀ i, ∀ᶠ r in 𝓝 t, 0 < σ i * f i r 1 := fun i => by
      obtain ⟨-, a, ha, ha'⟩ := hG i
      have h1 : f i t 1 = σ i * a := by
        simpa [hfdef, across_apply] using congrArg (fun z : Plane => z 0) ha'
      refine ((continuousAt_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
        ).continuousAt.comp ((hfs i).continuousOn.continuousAt
          (Ioo_mem_nhds (by linarith) (by linarith))))).preimage_mem_nhds (Ioi_mem_nhds ?_))
      rcases hσ i with h | h <;> simp [h1, h, ha]
    obtain ⟨e, he, hee⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
    exact ⟨e, he, fun i r hr => hee (by rwa [Real.dist_eq]) i⟩
  set ρ := min δ₁ δ₂
  have hρ : 0 < ρ := lt_min hδ₁ hδ₂
  have hsub : Ioo (t - ρ) (t + ρ) ⊆ Ioo (t - δ₀) (t + δ₀) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])
  set δ := ρ / 4 with hδdef
  obtain ⟨H, D₂, hD₂, hD₂S, hHs, hHC, hH0, hHi, hHd, hH⟩ := exists_horizontal (t := t)
    (show 0 < δ by positivity) hb hbS (show 2 * δ < ρ by linarith) (fun i => (hfs i).mono hsub)
    (fun i r hr h => by
      have := hsign i r (lt_of_lt_of_le (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        (min_le_right _ _))
      simp [h] at this)
  have hH1 : Differentiable ℝ (H 1) :=
    ((hHs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) :)
  refine ⟨fun s x => H s (G s x), D₁ ∪ D₂, δ, by positivity, by linarith [min_le_left δ₁ δ₂],
    hD₁.union hD₂, union_subset hD₁S hD₂S, hHs.comp (contDiff_fst.prodMk hGs), fun s x hx => ?_,
    fun x => by simp [hG0, hH0], fun s => (hHi s).comp (hGi s), fun s x => ?_, fun x hx => ?_,
    fun i => ⟨fun r hr => ?_, fun r hr => ?_⟩⟩
  · rw [mem_columns, not_and] at hx
    have h1 : x ∉ columns (t - δ₀ / 2) (t + δ₀ / 2) D₁ := fun h => by
      obtain ⟨h1, h2⟩ := mem_columns.1 h
      exact hx ⟨by linarith [h1.1], by linarith [h1.2]⟩ (.inl h2)
    have h2 : x ∉ columns (t - 2 * δ) (t + 2 * δ) D₂ := fun h => by
      obtain ⟨h1, h2⟩ := mem_columns.1 h
      exact hx ⟨by linarith [h1.1, min_le_left δ₁ δ₂], by linarith [h1.2, min_le_left δ₁ δ₂]⟩
        (.inr h2)
    show H s (G s x) = x
    rw [hGC s x h1, hHC s x h2]
  · show Injective (fderiv ℝ (H s ∘ G s) x)
    have h := fderiv_comp x (g := H s) (f := G s)
      ((hHs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
      ((hGs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
    rw [h]
    exact (hHd s _).comp (hGd s x)
  · by_contra hn
    have h : G 1 x ∉ columns (t - 2 * δ) (t + 2 * δ) D₂ := fun h => by
      have h1 := (mem_columns.1 h).1
      rw [hGlev] at h1
      exact hn (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    replace hx : |H 1 (G 1 x) 0 - t| ≤ δ := hx
    rw [hHC 1 _ h, hGlev] at hx
    linarith
  · show H 1 (G 1 (join r (c i r))) = _
    rw [(hG i).1 r (by linarith [min_le_left δ₁ δ₂]), (hH i).1]
  refine ⟨f i r 1, hsign i r (by linarith [min_le_right δ₁ δ₂]), ?_⟩
  show fderiv ℝ (H 1 ∘ G 1) (join r (c i r)) (F i r) = _
  rw [fderiv_comp _ (hH1 _) (hG1.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    (hG i).1 r (by linarith [min_le_left δ₁ δ₂])]
  exact (hH i).2 r hr

end Canon.Skein.Level
