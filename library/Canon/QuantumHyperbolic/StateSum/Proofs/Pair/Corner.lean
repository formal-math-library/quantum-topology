/-
Edges and pairs of edges which are smooth curves in a chart are straight.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Arc
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.EdgeCurve

/-!
# Straight edges and straight corners

A homeomorph of an edge is straight at an interior point where it is in a chart a smooth curve of
the weight with non-zero velocity; this holds in a chart regular at the point. A homeomorph of two
edges with a common end is straight there when it is one smooth curve in a chart, run through by
the one edge backwards and by the other forwards.

## Main results

* `SpineCalculus.isStraightAt_image_edge`
* `SpineCalculus.isStraightAt_edge_of_regular`
* `SpineCalculus.isStraightAt_image_corner`
-/

noncomputable section

open Set Filter Topology Manifold3 Manifold3.Weights
open scoped Manifold ContDiff

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : Type*} [DecidableEq V] {W : Weights M V} {u w w₁ w₂ : V}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {X : Set M}

/-- A homeomorph of a set which near an interior point of an edge is that edge is straight at the
image of the point when it is in a chart a smooth curve of the weight with non-zero velocity. -/
theorem isStraightAt_image_edge (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hne : w ≠ u)
    (hf : ({u, w} : Finset V) ∈ W.faces) (hX : W.closedFace ({u, w} : Finset V) ⊆ X) {p : M}
    (hp : p ∈ W.closedFace ({u, w} : Finset V)) (h01 : W.weight w p ∈ Ioo (0 : ℝ) 1)
    (hloc : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ W.closedFace ({u, w} : Finset V)) (Ψ : M ≃ₜ M)
    (hsrc : Ψ p ∈ φ.source) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hpI : W.weight w p ∈ I) (hγ : ContDiffOn ℝ ∞ γ I) (hγ0 : deriv γ (W.weight w p) ≠ 0)
    (heq : ∀ᶠ z in 𝓝 p, z ∈ W.closedFace ({u, w} : Finset V) → φ (Ψ z) = γ (W.weight w z)) :
    IsStraightAt (Ψ '' X) (Ψ p) := by
  obtain ⟨c, hc, hcτ, hcinv⟩ := exists_edgePoint hne hf
  have hσp : W.weight w (Ψ.symm (Ψ p)) = W.weight w p := by rw [Ψ.symm_apply_apply]
  have hback : Tendsto Ψ.symm (𝓝 (Ψ p)) (𝓝 p) := by
    simpa using Ψ.symm.continuous.tendsto (Ψ p)
  refine isStraightAt_of_arc hφ hsrc (σ := fun q => W.weight w (Ψ.symm q))
    (γ := γ) ((W.continuous_weight w).comp Ψ.symm.continuous).continuousAt hI (by simpa [hσp])
    hγ (by simpa [hσp]) (by simpa using heq.self_of_nhds hp) ?_ ?_
  · filter_upwards [hback.eventually hloc, hback.eventually heq] with q h1 h2 hq
    obtain ⟨z, hz, rfl⟩ := hq
    simp only [Ψ.symm_apply_apply] at h1 h2 ⊢
    exact h2 (h1 hz)
  · show ∀ᶠ τ in 𝓝 (W.weight w (Ψ.symm (Ψ p))), _
    rw [hσp]
    have hct : ContinuousAt c (W.weight w p) := hc.continuousAt (Icc_mem_nhds h01.1 h01.2)
    rw [ContinuousAt, hcinv p hp] at hct
    filter_upwards [Icc_mem_nhds h01.1 h01.2, hct.eventually heq,
      hct.eventually (Ψ.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds hsrc))]
      with τ hτ h1 h2
    have he := h1 (hcτ τ hτ).1
    rw [(hcτ τ hτ).2] at he
    refine ⟨he ▸ φ.map_source h2, ?_⟩
    rw [← he, φ.left_inv h2]
    exact mem_image_of_mem _ (hX (hcτ τ hτ).1)

/-- A set which near an interior point of an edge is that edge is straight there when a chart of
the smooth structure is regular at the point. -/
theorem isStraightAt_edge_of_regular (P : VertexMaps W)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hne : w ≠ u)
    (hf : ({u, w} : Finset V) ∈ W.faces) (hX : W.closedFace ({u, w} : Finset V) ⊆ X) {p : M}
    (hp : p ∈ W.closedFace ({u, w} : Finset V)) (h01 : W.weight w p ∈ Ioo (0 : ℝ) 1)
    (hloc : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ W.closedFace ({u, w} : Finset V))
    (hsrc : p ∈ φ.source) (hreg : W.IsRegularAt φ p) : IsStraightAt X p := by
  classical
  obtain ⟨t, ht, hts, htc⟩ := P.exists_tetrahedron hf
  obtain ⟨G, hG, hinj, he⟩ := hreg t ht htc (hp.trans hts)
  let b : ℝ → t → ℝ := fun σ k => if (k : V) = w then σ else if (k : V) = u then 1 - σ else 0
  let b' : t → ℝ := fun k => if (k : V) = w then 1 else if (k : V) = u then -1 else 0
  have hbs : ContDiff ℝ ∞ b := contDiff_pi.2 fun k => by
    simp only [b]
    split_ifs
    exacts [contDiff_id, contDiff_const.sub contDiff_id, contDiff_const]
  have hb : ∀ q ∈ W.closedFace ({u, w} : Finset V), W.wt t q = b (W.weight w q) := fun q hq =>
    funext fun k => by
      show W.weight k q = _
      simp only [b]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
        linarith [weight_add_eq_one_of_mem_edge hne hq]
      · exact weight_eq_zero fun h => by simpa [h1, h2] using hq h
  set τ₀ := W.weight w p
  have hG' : ∀ᶠ σ in 𝓝 τ₀, ContDiffAt ℝ ∞ G (b σ) := by
    refine (?_ : Tendsto b (𝓝 τ₀) (𝓝 (W.wt t p))).eventually hG
    rw [hb p hp]
    exact hbs.continuous.tendsto τ₀
  obtain ⟨I, hI, hIo, hpI⟩ := eventually_nhds_iff.1 hG'
  have hbd : HasDerivAt b b' τ₀ := hasDerivAt_pi.2 fun k => by
    simp only [b, b']
    split_ifs
    exacts [hasDerivAt_id τ₀, (hasDerivAt_id τ₀).const_sub 1, hasDerivAt_const τ₀ 0]
  have hsum : ∑ k, b' k = 0 := by
    rw [show ∑ k, b' k =
        ∑ k : t, (fun k : V => if k = w then (1 : ℝ) else if k = u then -1 else 0) k
      from rfl, Finset.sum_coe_sort t fun k => if k = w then (1 : ℝ) else if k = u then -1 else 0,
      ← Finset.sum_subset hts fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2], Finset.sum_pair hne.symm]
    simp [hne.symm]
  have hγd : HasDerivAt (G ∘ b) (fderiv ℝ G (W.wt t p) b') τ₀ := by
    refine HasFDerivAt.comp_hasDerivAt τ₀ ?_ hbd
    rw [← hb p hp]
    exact (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have := isStraightAt_image_edge hφ hne hf hX hp h01 hloc (Homeomorph.refl M) hsrc hIo hpI
    (γ := G ∘ b) (fun σ hσ => ((hI σ hσ).comp σ hbs.contDiffAt).contDiffWithinAt)
    (by
      rw [hγd.deriv]
      intro h0
      simpa [b'] using congrFun (hinj b' hsum h0) ⟨w, hts (by simp)⟩)
    (by
      filter_upwards [eventually_nhdsWithin_iff.1 he] with z hz hzf
      simpa [hb z hzf] using hz (hzf.trans hts))
  simpa using this

/-- A homeomorph of a set which near a vertex is two edges from it is straight at the image of the
vertex when in a chart it is one smooth curve with non-zero velocity, run through by the first
edge backwards and by a positive multiple of the weight by the second forwards. -/
theorem isStraightAt_image_corner (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw₁ : w₁ ≠ u)
    (hw₂ : w₂ ≠ u) (hw : w₁ ≠ w₂) (hf₁ : ({u, w₁} : Finset V) ∈ W.faces)
    (hf₂ : ({u, w₂} : Finset V) ∈ W.faces)
    (hX : W.closedFace ({u, w₁} : Finset V) ∪ W.closedFace ({u, w₂} : Finset V) ⊆ X) {p₀ : M}
    (hu : W.carrier p₀ = {u})
    (hloc : ∀ᶠ z in 𝓝 p₀, z ∈ X →
      z ∈ W.closedFace ({u, w₁} : Finset V) ∪ W.closedFace ({u, w₂} : Finset V))
    (Ψ : M ≃ₜ M) (hsrc : Ψ p₀ ∈ φ.source) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hγ0 : deriv γ 0 ≠ 0) {c : ℝ} (hc : 0 < c)
    (h₁ : ∀ᶠ z in 𝓝 p₀, z ∈ W.closedFace ({u, w₁} : Finset V) →
      φ (Ψ z) = γ (-W.weight w₁ z))
    (h₂ : ∀ᶠ z in 𝓝 p₀, z ∈ W.closedFace ({u, w₂} : Finset V) →
      φ (Ψ z) = γ (c * W.weight w₂ z)) :
    IsStraightAt (Ψ '' X) (Ψ p₀) := by
  obtain ⟨c₁, hc₁, hc₁τ, hc₁inv⟩ := exists_edgePoint hw₁ hf₁
  obtain ⟨c₂, hc₂, hc₂τ, hc₂inv⟩ := exists_edgePoint hw₂ hf₂
  have hz₁ : W.weight w₁ p₀ = 0 := weight_eq_zero (by simp [hu, hw₁])
  have hz₂ : W.weight w₂ p₀ = 0 := weight_eq_zero (by simp [hu, hw₂])
  have hp₁ : p₀ ∈ W.closedFace ({u, w₁} : Finset V) :=
    show W.carrier p₀ ⊆ ({u, w₁} : Finset V) from hu ▸ Finset.singleton_subset_iff.2 (by simp)
  have hp₂ : p₀ ∈ W.closedFace ({u, w₂} : Finset V) :=
    show W.carrier p₀ ⊆ ({u, w₂} : Finset V) from hu ▸ Finset.singleton_subset_iff.2 (by simp)
  set σ : M → ℝ := fun q => c * W.weight w₂ (Ψ.symm q) - W.weight w₁ (Ψ.symm q)
  have hσ0 : σ (Ψ p₀) = 0 := by simp [σ, hz₁, hz₂]
  have hback : Tendsto Ψ.symm (𝓝 (Ψ p₀)) (𝓝 p₀) := by
    simpa using Ψ.symm.continuous.tendsto (Ψ p₀)
  have hoff : ∀ {v v' : V}, v' ≠ u → v' ≠ v → ∀ z ∈ W.closedFace ({u, v} : Finset V),
      W.weight v' z = 0 := fun {v v'} h h' z hz =>
    weight_eq_zero fun hm => by simpa [h, h'] using hz hm
  refine isStraightAt_of_arc hφ hsrc (σ := σ) (γ := γ)
    ((continuous_const.mul ((W.continuous_weight w₂).comp Ψ.symm.continuous)).sub
      ((W.continuous_weight w₁).comp Ψ.symm.continuous)).continuousAt isOpen_univ (mem_univ _)
    hγ.contDiffOn (hσ0.symm ▸ hγ0) (by simpa [hσ0, hz₁] using h₁.self_of_nhds hp₁) ?_ ?_
  · filter_upwards [hback.eventually hloc, hback.eventually h₁, hback.eventually h₂]
      with q h h1 h2 hq
    obtain ⟨z, hz, rfl⟩ := hq
    simp only [Ψ.symm_apply_apply] at h h1 h2
    rcases h hz with hzf | hzf
    · simp [σ, h1 hzf, hoff hw₂ hw.symm z hzf]
    · simp [σ, h2 hzf, hoff hw₁ hw z hzf]
  · rw [hσ0]
    have hside : ∀ (cv : ℝ → M), ContinuousOn cv (Icc 0 1) → cv 0 = p₀ →
        ∀ (Q : M → Prop), (∀ᶠ z in 𝓝 p₀, Q z) →
        ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] 0, Q (cv τ) ∧ Ψ (cv τ) ∈ φ.source := by
      intro cv hcv h0 Q hQ
      have h := hcv 0 (left_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt, h0] at h
      exact h.eventually (hQ.and
        (Ψ.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds hsrc)))
    obtain ⟨ε₁, hε₁, he₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (hside c₁ hc₁ (hz₁ ▸ hc₁inv p₀ hp₁) _ h₁))
    obtain ⟨ε₂, hε₂, he₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (hside c₂ hc₂ (hz₂ ▸ hc₂inv p₀ hp₂) _ h₂))
    refine Metric.eventually_nhds_iff.2
      ⟨min (min ε₁ 1) (c * min ε₂ 1), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq, sub_zero] at hs
    obtain ⟨hs₁, hs₂⟩ := lt_min_iff.1 hs
    rcases le_or_gt s 0 with h | h
    · rw [abs_of_nonpos h] at hs₁
      have hI : -s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [min_le_right ε₁ 1]⟩
      obtain ⟨hv, hsrc'⟩ := he₁ (show dist (-s) 0 < ε₁ by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonpos h]
        linarith [min_le_left ε₁ 1]) hI
      have he := hv (hc₁τ _ hI).1
      rw [(hc₁τ _ hI).2, neg_neg] at he
      refine ⟨he ▸ φ.map_source hsrc', ?_⟩
      rw [← he, φ.left_inv hsrc']
      exact mem_image_of_mem _ (hX (Or.inl (hc₁τ _ hI).1))
    · rw [abs_of_pos h] at hs₂
      have hlt : s / c < min ε₂ 1 := by
        rw [div_lt_iff₀ hc]
        linarith
      have hI : s / c ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by linarith [min_le_right ε₂ 1]⟩
      obtain ⟨hv, hsrc'⟩ := he₂ (show dist (s / c) 0 < ε₂ by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith [min_le_left ε₂ 1]) hI
      have he := hv (hc₂τ _ hI).1
      rw [(hc₂τ _ hI).2, mul_div_cancel₀ _ hc.ne'] at he
      refine ⟨he ▸ φ.map_source hsrc', ?_⟩
      rw [← he, φ.left_inv hsrc']
      exact mem_image_of_mem _ (hX (Or.inr (hc₂τ _ hI).1))

end SpineCalculus

end
