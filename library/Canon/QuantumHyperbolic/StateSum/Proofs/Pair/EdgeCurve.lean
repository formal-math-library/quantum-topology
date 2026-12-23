/-
Edges of a triangulated 3-manifold as curves parametrised by a weight.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Regular

/-!
# Edges as curves

The points of an edge are parametrised continuously by their weight at one end. Near an end at
which a chart is regular the edge is in the chart a smooth curve of this weight, and a map linear
in the weights which vanishes at that end is a multiple of the weight along it.

## Main results

* `SpineCalculus.exists_edgePoint`
* `SpineCalculus.exists_edgeCurve`
-/

noncomputable section

open Set Filter Topology Manifold3 Manifold3.Weights
open scoped ContDiff

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] {W : Weights M V} {u w : V}

/-- A point of an edge has weights at its ends adding up to one. -/
theorem weight_add_eq_one_of_mem_edge (hne : w ≠ u) {q : M}
    (hq : q ∈ W.closedFace ({u, w} : Finset V)) : W.weight u q + W.weight w q = 1 := by
  rw [← Finset.sum_pair (f := fun k => W.weight k q) hne.symm]
  exact sum_eq_one hq

/-- Along an edge a map linear in the weights vanishing at one end is a multiple of the weight at
the other. -/
theorem linearMapAt_edge {F : Type*} [AddCommGroup F] [Module ℝ F] {d : V → F} (hd : d u = 0)
    (hne : w ≠ u) (hf : ({u, w} : Finset V) ∈ W.faces) {q : M}
    (hq : q ∈ W.closedFace ({u, w} : Finset V)) :
    W.linearMapAt d u q = W.weight w q • d w := by
  rw [linearMapAt_eq d hf (Finset.mem_insert_self u _) hq, Finset.sum_pair hne.symm, hd,
    smul_zero, zero_add]

/-- The points of an edge, parametrised continuously by the weight at one end. -/
theorem exists_edgePoint (hne : w ≠ u) (hf : ({u, w} : Finset V) ∈ W.faces) :
    ∃ c : ℝ → M, ContinuousOn c (Icc 0 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ W.closedFace ({u, w} : Finset V) ∧ W.weight w (c τ) = τ) ∧
      ∀ q ∈ W.closedFace ({u, w} : Finset V), c (W.weight w q) = q := by
  classical
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ q ∈ W.closedFace ({u, w} : Finset V), W.weight w q = τ := by
    intro τ hτ
    obtain ⟨q, hq⟩ := W.exists_point _ hf (fun k => if k = w then τ else 1 - τ) (fun k _ => by
        split_ifs
        exacts [hτ.1, sub_nonneg.2 hτ.2])
      (by simp [Finset.sum_pair hne.symm, hne.symm])
    refine ⟨q, fun k hk => ?_, by simp [hq w]⟩
    by_contra hks
    have h := W.mem_carrier.1 hk
    rw [hq k, indicator_of_notMem (fun h => hks (Finset.mem_coe.1 h))] at h
    exact lt_irrefl _ h
  obtain ⟨p, -, -⟩ := hpt 0 (left_mem_Icc.2 zero_le_one)
  have : Nonempty M := ⟨p⟩
  choose! c hc hcw using hpt
  have heq : ∀ q ∈ W.closedFace ({u, w} : Finset V), ∀ q' ∈ W.closedFace ({u, w} : Finset V),
      W.weight w q = W.weight w q' → q = q' := fun q hq q' hq' h => by
    refine wt_injOn ({u, w} : Finset V) hq hq' (funext fun k => ?_)
    rcases Finset.mem_insert.1 k.2 with hk | hk
    · show W.weight k q = W.weight k q'
      rw [hk]
      linarith [weight_add_eq_one_of_mem_edge hne hq, weight_add_eq_one_of_mem_edge hne hq']
    · show W.weight k q = W.weight k q'
      rw [Finset.mem_singleton.1 hk, h]
  refine ⟨c, fun τ hτ => ?_, fun τ hτ => ⟨hc τ hτ, hcw τ hτ⟩, fun q hq => ?_⟩
  · refine (tendsto_of_wt hf (hc τ hτ) (eventually_nhdsWithin_of_forall hc) ?_).mono_right
      nhdsWithin_le_nhds
    let b : ℝ → ({u, w} : Finset V) → ℝ := fun σ k => if (k : V) = w then σ else 1 - σ
    have hb : ∀ σ ∈ Icc (0 : ℝ) 1, W.wt ({u, w} : Finset V) (c σ) = b σ := fun σ hσ =>
      funext fun k => by
        show W.weight k (c σ) = _
        rcases Finset.mem_insert.1 k.2 with hk | hk
        · simp only [b, hk, hne.symm, if_false]
          linarith [weight_add_eq_one_of_mem_edge hne (hc σ hσ), hcw σ hσ]
        · simp only [b, Finset.mem_singleton.1 hk, if_true, hcw σ hσ]
    rw [hb τ hτ]
    have hbc : Continuous b := continuous_pi fun k => by
      simp only [b]
      split_ifs <;> fun_prop
    exact ((hbc.tendsto τ).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun σ hσ => (hb σ hσ).symm)
  · have h01 : W.weight w q ∈ Icc (0 : ℝ) 1 := ⟨W.weight_nonneg w q, weight_le_one w q⟩
    exact heq _ (hc _ h01) _ hq (hcw _ h01)

/-- Near an end at which a chart is regular an edge is in the chart a smooth curve. -/
theorem exists_edgeCurve [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (P : VertexMaps W)
    {φ : M → EuclideanSpace ℝ (Fin 3)} {p₀ : M} (hu : W.carrier p₀ = {u})
    (hreg : W.IsRegularAt φ p₀) (hne : w ≠ u) (hf : ({u, w} : Finset V) ∈ W.faces) :
    ∃ (ε : ℝ) (Q : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < ε ∧ ε ≤ 1 ∧
      ContDiffOn ℝ ∞ Q (Ioo (-ε) ε) ∧
      ∀ q ∈ W.closedFace ({u, w} : Finset V), W.weight w q < ε → φ q = Q (W.weight w q) := by
  classical
  obtain ⟨t, ht, hts, htc⟩ := P.exists_tetrahedron hf
  obtain ⟨G, hG, -, he⟩ := hreg t ht htc (hu ▸ Finset.singleton_subset_iff.2 (hts (by simp)))
  obtain ⟨c, hc, hcτ, hcinv⟩ := exists_edgePoint hne hf
  let b : ℝ → t → ℝ := fun σ k => if (k : V) = w then σ else if (k : V) = u then 1 - σ else 0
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
  have hp₀ : p₀ ∈ W.closedFace ({u, w} : Finset V) :=
    show W.carrier p₀ ⊆ ({u, w} : Finset V) from hu ▸ Finset.singleton_subset_iff.2 (by simp)
  have hw₀ : W.weight w p₀ = 0 := weight_eq_zero (by simp [hu, hne])
  have hc0 : c 0 = p₀ := hw₀ ▸ hcinv p₀ hp₀
  have htend : Tendsto c (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[W.closedFace t] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hc0] using (hc 0 (left_mem_Icc.2 zero_le_one)).tendsto,
      eventually_nhdsWithin_of_forall fun σ hσ => (hcτ σ hσ).1.trans hts⟩
  have hb0 : Tendsto b (𝓝 0) (𝓝 (W.wt t p₀)) := by
    simpa [hb p₀ hp₀, hw₀] using hbs.continuous.tendsto 0
  obtain ⟨ε, hε, hεev⟩ := Metric.eventually_nhds_iff.1
    ((hb0.eventually hG).and (eventually_nhdsWithin_iff.1 (htend.eventually he)))
  refine ⟨min ε 1, G ∘ b, lt_min hε one_pos, min_le_right _ _, fun σ hσ => ?_, fun q hq hlt => ?_⟩
  · have h := hσ.1
    have h' := hσ.2
    exact ((hεev (show dist σ 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [min_le_left ε 1])).1.comp σ hbs.contDiffAt).contDiffWithinAt
  · have h01 : W.weight w q ∈ Icc (0 : ℝ) 1 := ⟨W.weight_nonneg w q, weight_le_one w q⟩
    have := (hεev (show dist (W.weight w q) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [min_le_left ε 1, h01.1])).2 h01
    rwa [hcinv q hq, hb q hq] at this

end SpineCalculus

end
