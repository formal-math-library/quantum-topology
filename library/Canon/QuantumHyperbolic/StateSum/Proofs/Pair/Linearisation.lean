/-
A chart regular at a vertex differs from its linearisation by a map of small Lipschitz constant.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Regular
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Lipschitz

/-!
# The linearisation of a regular chart at a vertex

A chart regular at a vertex of a triangulated 3-manifold has on each tetrahedron at the vertex a
differential in the weights, and these agree on common edges. They make up a map linear in the
weights, the linearisation. On small balls of the chart its difference from the chart has as small
a Lipschitz constant as desired.

## Main results

* `SpineCalculus.exists_linearisation`
-/

noncomputable section

open Set Filter Topology Metric Manifold3 Manifold3.Weights
open scoped ContDiff

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : Type*} [DecidableEq V] {W : Weights M V}

/-- A chart regular at the vertex `u` has a linearisation there: values at the vertices near `u`,
not zero at the other ends of its edges, whose map linear in the weights differs from the chart,
read in the chart, by a map with small Lipschitz constant on small balls. -/
theorem exists_linearisation (P : VertexMaps W)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {p₀ : M} {u : V}
    (hu : W.carrier p₀ = {u}) (hp : p₀ ∈ φ.source) (hreg : W.IsRegularAt φ p₀) :
    ∃ d : V → EuclideanSpace ℝ (Fin 3), d u = 0 ∧
      (∀ w, w ≠ u → {u, w} ∈ W.faces → d w ≠ 0) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (φ p₀) r ⊆ φ.target ∧
        φ.symm '' closedBall (φ p₀) r ⊆ W.openStar {u} ∧
        ∀ y ∈ closedBall (φ p₀) r, ∀ z ∈ closedBall (φ p₀) r,
          ‖(φ p₀ + W.linearMapAt d u (φ.symm y) - y) -
            (φ p₀ + W.linearMapAt d u (φ.symm z) - z)‖ ≤ η * ‖y - z‖ := by
  classical
  have hT : {t ∈ W.faces | u ∈ t ∧ t.card = 4}.Finite :=
    (W.finite_star u).subset fun t ht => ⟨ht.1, ht.2.1⟩
  set T := {t ∈ W.faces | u ∈ t ∧ t.card = 4}
  have hmodel : ∀ t : Finset V, ∃ G : (t → ℝ) → EuclideanSpace ℝ (Fin 3), t ∈ T →
      ContDiffAt ℝ ∞ G (W.wt t p₀) ∧
      (∀ d : t → ℝ, ∑ k, d k = 0 → fderiv ℝ G (W.wt t p₀) d = 0 → d = 0) ∧
      ∀ᶠ q in 𝓝[W.closedFace t] p₀, φ q = G (W.wt t q) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨G, hG, hinj, he⟩ := hreg t ht.1 ht.2.2 (hu ▸ Finset.singleton_subset_iff.2 ht.2.1)
      exact ⟨G, fun _ => ⟨hG.self_of_nhds, hinj, he⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose G hG using hmodel
  have hpu : ∀ t ∈ T, W.carrier p₀ ⊆ t := fun t ht => hu ▸ Finset.singleton_subset_iff.2 ht.2.1
  let L : ∀ t : Finset V, (t → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    fderiv ℝ (G t) (W.wt t p₀)
  let vec : ∀ t : Finset V, V → t → ℝ := fun t w k =>
    (if (k : V) = w then 1 else 0) - W.weight k p₀
  have hvsum : ∀ t ∈ T, ∀ w ∈ t, ∑ k, vec t w k = 0 := fun t ht w hw => by
    have h1 : ∑ k : t, W.weight k p₀ = 1 := sum_wt (hpu t ht)
    have h2 : ∑ k : t, (if (k : V) = w then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_coe_sort t fun k => if k = w then (1 : ℝ) else 0,
        Finset.sum_ite_eq' t w, if_pos hw]
    simp only [vec, Finset.sum_sub_distrib, h1, h2, sub_self]
  let d : V → EuclideanSpace ℝ (Fin 3) := fun w =>
    if h : ∃ t, t ∈ T ∧ w ∈ t then L h.choose (vec h.choose w) else 0
  -- the differentials of two tetrahedra agree on their common edges
  have hd : ∀ t ∈ T, ∀ w ∈ t, d w = L t (vec t w) := by
    intro t ht w hw
    have hex : ∃ t, t ∈ T ∧ w ∈ t := ⟨t, ht, hw⟩
    simp only [d, dif_pos hex]
    obtain ⟨ht', hw'⟩ := hex.choose_spec
    set t' := hex.choose
    let Rl : (t → ℝ) →L[ℝ] (t' → ℝ) := ContinuousLinearMap.pi fun k : t' =>
      if h : (k : V) ∈ t then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : t => ℝ) ⟨k, h⟩
      else 0
    have hRl : ∀ (x : t → ℝ) (f : V → ℝ), (∀ k : t, x k = f k) → (∀ k : t', (k : V) ∉ t → f k = 0) →
        ∀ k : t', Rl x k = f k := fun x f hx hf k => by
      by_cases h : (k : V) ∈ t
      · simp [Rl, h, hx]
      · simp [Rl, h, hf k h]
    have hs : ({u, w} : Finset V) ⊆ t :=
      Finset.insert_subset ht.2.1 (Finset.singleton_subset_iff.2 hw)
    have hs' : ({u, w} : Finset V) ⊆ t' :=
      Finset.insert_subset ht'.2.1 (Finset.singleton_subset_iff.2 hw')
    have hps : W.carrier p₀ ⊆ ({u, w} : Finset V) := by simp [hu]
    have hwt : ∀ q ∈ W.closedFace {u, w}, W.wt t' q = Rl (W.wt t q) := fun q hq => funext fun k =>
      (hRl _ (fun v => W.weight v q) (fun _ => rfl)
        (fun k hk => weight_eq_zero fun h => hk (hs (hq h))) k).symm
    obtain ⟨hG', -, he'⟩ := hG t' ht'
    obtain ⟨hG₁, -, he⟩ := hG t ht
    have hb : Rl (W.wt t p₀) = W.wt t' p₀ := (hwt p₀ hps).symm
    have hcomp : HasFDerivAt (G t' ∘ Rl) ((L t').comp Rl) (W.wt t p₀) := by
      refine HasFDerivAt.comp _ ?_ Rl.hasFDerivAt
      rw [hb]
      exact (hG'.differentiableAt (by simp)).hasFDerivAt
    have := fderiv_eq_of_eventuallyEq (G := G t) (G' := G t' ∘ Rl) ht.1 hs hps
      (hG₁.differentiableAt (by simp)) hcomp.differentiableAt (by
        filter_upwards [he.filter_mono (nhdsWithin_mono _ fun q hq => hq.trans hs),
          he'.filter_mono (nhdsWithin_mono _ fun q hq => hq.trans hs'), self_mem_nhdsWithin]
          with q h1 h2 h3
        rw [Function.comp_apply, ← hwt q h3, ← h1, h2])
      (hvsum t ht w hw) (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have : W.weight k p₀ = 0 := weight_eq_zero (by simp [hu, hk.1])
        simp [vec, hk.2, this])
    show fderiv ℝ (G t') _ _ = fderiv ℝ (G t) _ _
    rw [this, hcomp.fderiv]
    show L t' _ = L t' (Rl (vec t w))
    refine congrArg (L t') (funext fun k => ?_)
    rw [hRl (vec t w) (fun v => (if v = w then 1 else 0) - W.weight v p₀) (fun _ => rfl)
      fun k hk => ?_]
    have hkw : (k : V) ≠ w := fun h => hk (h ▸ hw)
    simp [hkw, weight_eq_zero fun h => hk (hpu t ht h)]
  -- on a tetrahedron the linearisation is its differential
  have hlin : ∀ t ∈ T, ∀ q ∈ W.closedFace t,
      W.linearMapAt d u q = L t (W.wt t q - W.wt t p₀) := by
    intro t ht q hq
    rw [linearMapAt_eq d ht.1 ht.2.1 hq, ← Finset.sum_coe_sort t]
    calc ∑ k : t, W.weight k q • d k = L t (∑ k : t, W.weight k q • vec t k) := by
          simp only [map_sum, map_smul, hd t ht _ (Subtype.coe_prop _)]
      _ = L t (W.wt t q - W.wt t p₀) := congrArg (L t) (funext fun j => by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec, mul_sub,
            Finset.sum_sub_distrib, ← Finset.sum_mul, Pi.sub_apply, mul_ite, mul_one, mul_zero,
            ← Subtype.ext_iff]
          rw [show ∑ k : t, W.weight k q = 1 from sum_wt hq, one_mul, Finset.sum_ite_eq]
          simp [wt])
  refine ⟨d, ?_, fun w hwu hw => ?_, fun η hη => ?_⟩
  · by_cases h : ∃ t, t ∈ T ∧ u ∈ t
    · obtain ⟨t, ht, hut⟩ := h
      rw [hd t ht u hut, show vec t u = 0 from funext fun k => ?_, map_zero]
      by_cases hk : (k : V) = u
      · simp [vec, hk, show W.weight u p₀ = 1 by simpa [hu] using W.sum_carrier p₀]
      · simp [vec, hk, weight_eq_zero (show (k : V) ∉ W.carrier p₀ by simp [hu, hk])]
    · simp only [d, dif_neg h]
  · obtain ⟨t, ht, hts, htc⟩ := P.exists_tetrahedron hw
    have htT : t ∈ T := ⟨ht, hts (by simp), htc⟩
    have hwt : w ∈ t := hts (by simp)
    intro h0
    rw [hd t htT w hwt] at h0
    have := congrFun ((hG t htT).2.1 _ (hvsum t htT w hwt) h0) ⟨w, hwt⟩
    simp [vec, weight_eq_zero (show w ∉ W.carrier p₀ by simp [hu, hwu])] at this
  -- on each tetrahedron near the vertex
  have key : ∀ t ∈ T, ∀ᶠ pq : M × M in 𝓝 p₀ ×ˢ 𝓝 p₀,
      pq.1 ∈ W.closedFace t → pq.2 ∈ W.closedFace t →
        ‖(W.linearMapAt d u pq.1 - φ pq.1) - (W.linearMapAt d u pq.2 - φ pq.2)‖ ≤
          η * ‖φ pq.1 - φ pq.2‖ := by
    intro t ht
    obtain ⟨hG₁, hinj, he⟩ := hG t ht
    let σ : (t → ℝ) →L[ℝ] ℝ := ∑ k, ContinuousLinearMap.proj k
    have hσ : ∀ x, σ x = ∑ k, x k := fun x => by simp [σ]
    have hker : LinearMap.ker ((L t).prod σ).toLinearMap = ⊥ :=
      by
        rw [LinearMap.ker_eq_bot']
        intro x hx
        exact hinj x ((hσ x).symm.trans (congrArg Prod.snd hx)) (congrArg Prod.fst hx)
    obtain ⟨K, hK, hK'⟩ := LinearMap.exists_antilipschitzWith _ hker
    have hKr : (0 : ℝ) < K := hK
    set η' := min 1 η / (2 * (K : ℝ))
    have hη' : 0 < η' := by positivity
    have hstr := (hG₁.hasStrictFDerivAt (by simp)).isLittleO.def hη'
    rw [nhds_prod_eq] at hstr
    have hwt := (continuous_wt (W := W) t).tendsto p₀
    filter_upwards [(hwt.prodMap hwt).eventually hstr,
      (eventually_nhdsWithin_iff.1 he).prod_mk (eventually_nhdsWithin_iff.1 he)]
      with ⟨y, z⟩ hyz ⟨hey, hez⟩ hy hz
    set Δ := W.wt t y - W.wt t z
    set g := G t (W.wt t y) - G t (W.wt t z)
    have hΔ : σ Δ = 0 := by rw [map_sub, hσ, hσ, sum_wt hy, sum_wt hz, sub_self]
    have h1 : ‖g - L t Δ‖ ≤ η' * ‖Δ‖ := hyz
    have h2 : ‖Δ‖ ≤ K * ‖L t Δ‖ := by
      have := hK'.le_mul_dist Δ 0
      simpa [hΔ, Prod.norm_def] using this
    have h3 : ‖L t Δ‖ ≤ ‖g‖ + ‖g - L t Δ‖ := norm_le_norm_add_norm_sub _ _
    have heq : η' * (2 * K) = min 1 η := div_mul_cancel₀ _ (by positivity)
    rw [hey hy, hez hz, hlin t ht y hy, hlin t ht z hz]
    have hrw : L t (W.wt t y - W.wt t p₀) - G t (W.wt t y) -
        (L t (W.wt t z - W.wt t p₀) - G t (W.wt t z)) = -(g - L t Δ) := by
      simp only [g, Δ, map_sub]
      abel
    rw [hrw, norm_neg]
    have h4 : 2 * (K * ‖g - L t Δ‖) ≤ ‖Δ‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * K by positivity),
        min_le_left (1 : ℝ) η, norm_nonneg Δ]
    have h5 : ‖Δ‖ ≤ 2 * K * ‖g‖ := by nlinarith
    calc ‖g - L t Δ‖ ≤ η' * ‖Δ‖ := h1
      _ ≤ η' * (2 * K * ‖g‖) := by gcongr
      _ = min 1 η * ‖g‖ := by rw [← heq]; ring
      _ ≤ η * ‖g‖ := by gcongr; exact min_le_right _ _
  obtain ⟨N, hN, hNkey⟩ : ∃ N ∈ 𝓝 p₀, ∀ t ∈ T, ∀ y ∈ N, ∀ z ∈ N,
      y ∈ W.closedFace t → z ∈ W.closedFace t →
        ‖(W.linearMapAt d u y - φ y) - (W.linearMapAt d u z - φ z)‖ ≤ η * ‖φ y - φ z‖ := by
    obtain ⟨N, hN, h⟩ := mem_prod_self_iff.1 (hT.eventually_all.2 key)
    exact ⟨N, hN, fun t ht y hy z hz => h (mk_mem_prod hy hz) t ht⟩
  have hN' : ∀ᶠ y in 𝓝 (φ p₀), y ∈ φ.target ∧ φ.symm y ∈ N ∩ W.openStar {u} := by
    have h := φ.continuousAt_symm (φ.map_source hp)
    rw [ContinuousAt, φ.left_inv hp] at h
    exact (φ.open_target.eventually_mem (φ.map_source hp)).and (h.eventually (inter_mem hN
      ((isOpen_openStar _).mem_nhds (show ({u} : Finset V) ⊆ W.carrier p₀ from hu.ge))))
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hN'
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hsub : closedBall (φ p₀) r ⊆ closedBall (φ p₀) ρ := closedBall_subset_closedBall hr.2.le
  refine ⟨fun y hy => (hball (hsub hy)).1, ?_, fun y hy z hz => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball (hsub hy)).2.2
  refine Canon.norm_sub_le_of_eventually_le (convex_closedBall _ _)
    (f := fun y => φ p₀ + W.linearMapAt d u (φ.symm y) - y) (fun x hx => ?_) hz hy
  obtain ⟨hxt, hxN, hxu⟩ := hball (hsub hx)
  have hev : ∀ᶠ y in 𝓝 x, W.carrier (φ.symm x) ⊆ W.carrier (φ.symm y) :=
    (φ.continuousAt_symm hxt).eventually (openStar_carrier_mem_nhds _)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy' hyr
  obtain ⟨hyt, hyN, hyu⟩ := hball (hsub hyr)
  obtain ⟨t, ht, hts, htc⟩ := P.exists_tetrahedron (W.carrier_mem (φ.symm y))
  have := hNkey t ⟨ht, hts (hyu (Finset.mem_singleton_self u)), htc⟩ _ hyN _ hxN hts (hy'.trans hts)
  rw [φ.right_inv hyt, φ.right_inv hxt] at this
  calc ‖φ p₀ + W.linearMapAt d u (φ.symm y) - y - (φ p₀ + W.linearMapAt d u (φ.symm x) - x)‖
      = ‖W.linearMapAt d u (φ.symm y) - y - (W.linearMapAt d u (φ.symm x) - x)‖ := by
        congr 1; abel
    _ ≤ η * ‖y - x‖ := this

end SpineCalculus

end
