/-
An orientation of a smoothed triangulated 3-manifold from signs of the listings of tetrahedra.
-/
import Canon.Manifold.Orientation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# Orientations from listings of the tetrahedra

In a smooth structure with charts regular on the closed tetrahedra a listing of the vertices of a
tetrahedron gives at each of its points a frame of edge directions.  Given signs of the listings
agreeing with the vertex maps, whether the frames follow the signs is locally constant along a
closed simplex, and at a vertex the vertex map shows that all do alike.  So one orientation of the
manifold gives each frame the sign of its listing.

## Main definitions

* `Manifold3.Weights.IsListing`: listings of tetrahedra.
* `Manifold3.Weights.edge`: the edge directions of a listing in the weights.
* `Manifold3.Weights.IsModelAt`: smooth models on a closed simplex.

## Main results

* `Manifold3.VertexMaps.exists_listedOrientation`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Manifold3

/-- The standard basis of space. -/
def stdBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem continuous_stdBasis_det :
    Continuous fun y : Fin 3 → EuclideanSpace ℝ (Fin 3) => stdBasis.det y := by
  simp only [Basis.det_apply]
  exact Continuous.matrix_det (continuous_matrix fun i j =>
    ((stdBasis.coord i).continuous_of_finiteDimensional).comp (continuous_apply j))

namespace Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] (W : Weights M V)

/-- A listing of the vertices of a tetrahedron. -/
def IsListing (u : Fin 4 → V) : Prop :=
  Injective u ∧ Finset.univ.image u ∈ W.faces

/-- The `i`th edge direction from the first vertex, in the weights. -/
def edge (t : Finset V) (u : Fin 4 → V) (i : Fin 3) : t → ℝ := fun k =>
  (if (k : V) = u i.succ then 1 else 0) - if (k : V) = u 0 then 1 else 0

/-- A smooth function of the weights that is the map on the closed simplex near the point. -/
structure IsModelAt (φ : M → EuclideanSpace ℝ (Fin 3)) (t : Finset V) (p : M)
    (G : (t → ℝ) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ᶠ x in 𝓝 (W.wt t p), ContDiffAt ℝ ∞ G x
  eq : ∀ᶠ q in 𝓝[W.closedFace t] p, φ q = G (W.wt t q)

/-- The map takes the edge directions of the listing to a positive frame. -/
def IsPositiveAt (φ : M → EuclideanSpace ℝ (Fin 3)) (p : M) (u : Fin 4 → V) : Prop :=
  ∀ G, W.IsModelAt φ (Finset.univ.image u) p G → 0 < stdBasis.det fun i =>
    fderiv ℝ G (W.wt (Finset.univ.image u) p) (edge _ u i)

variable {W} {φ : M → EuclideanSpace ℝ (Fin 3)} {p : M} {u : Fin 4 → V}

theorem sum_edge (u : Fin 4 → V) (i : Fin 3) : ∑ k, edge (Finset.univ.image u) u i k = 0 := by
  classical
  have h : ∀ a ∈ Finset.univ.image u,
      ∑ k : ↥(Finset.univ.image u), (if (k : V) = a then (1 : ℝ) else 0) = 1 := fun a ha => by
    rw [Finset.sum_coe_sort (Finset.univ.image u) fun k => if k = a then (1 : ℝ) else 0,
      Finset.sum_ite_eq', if_pos ha]
  simp only [edge, Finset.sum_sub_distrib,
    h _ (Finset.mem_image_of_mem u (Finset.mem_univ _)), sub_self]

theorem IsListing.card (hu : W.IsListing u) : (Finset.univ.image u).card = 4 := by
  rw [Finset.card_image_of_injective _ hu.1, Finset.card_univ, Fintype.card_fin]

/-- Two models have the same differential on the directions of a listing. -/
theorem IsModelAt.fderiv_eq {G G' : (↥(Finset.univ.image u) → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hu : W.IsListing u) (hp : W.carrier p ⊆ Finset.univ.image u)
    (hG : W.IsModelAt φ _ p G) (hG' : W.IsModelAt φ _ p G') (i : Fin 3) :
    fderiv ℝ G (W.wt _ p) (edge _ u i) = fderiv ℝ G' (W.wt _ p) (edge _ u i) :=
  fderiv_eq_of_eventuallyEq hu.2 subset_rfl hp (hG.smooth.self_of_nhds.differentiableAt (by simp))
    (hG'.smooth.self_of_nhds.differentiableAt (by simp))
    ((hG.eq.and hG'.eq).mono fun _ h => h.1.symm.trans h.2) (sum_edge u i)
    fun k hk => absurd k.2 hk

/-- A regular map has a model in which a listing gives a frame. -/
theorem exists_frame (hu : W.IsListing u) (hp : W.carrier p ⊆ Finset.univ.image u)
    (hreg : W.IsRegularAt φ p) :
    ∃ G, W.IsModelAt φ (Finset.univ.image u) p G ∧ LinearIndependent ℝ fun i =>
      fderiv ℝ G (W.wt (Finset.univ.image u) p) (edge _ u i) := by
  classical
  obtain ⟨G, h1, hinj, h2⟩ := hreg _ hu.2 hu.card hp
  refine ⟨G, ⟨h1, h2⟩, Fintype.linearIndependent_iff.2 fun c hc j => ?_⟩
  simp only [← map_smul, ← map_sum] at hc
  have hd := congrFun (hinj _ (by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_edge, mul_zero, Finset.sum_const_zero]) hc)
    ⟨u j.succ, Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
  simpa [edge, hu.1.eq_iff, Fin.succ_ne_zero] using hd

/-- A listing that gives a frame has a nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent {y : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hy : LinearIndependent ℝ y) : stdBasis.det y ≠ 0 :=
  ((Module.Basis.is_basis_iff_det stdBasis).1 ⟨hy, hy.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero

/-- One model decides whether a listing gives a positive frame. -/
theorem IsModelAt.isPositiveAt_iff
    {G : (↥(Finset.univ.image u) → ℝ) → EuclideanSpace ℝ (Fin 3)} (hu : W.IsListing u)
    (hp : W.carrier p ⊆ Finset.univ.image u) (hG : W.IsModelAt φ _ p G) :
    W.IsPositiveAt φ p u ↔ 0 < stdBasis.det fun i => fderiv ℝ G (W.wt _ p) (edge _ u i) := by
  refine ⟨fun h => h G hG, fun h G' hG' => ?_⟩
  rwa [funext fun i => hG'.fderiv_eq hu hp hG i]

/-- The frame of a listing has a nonzero determinant in every model. -/
theorem IsModelAt.det_ne_zero
    {G : (↥(Finset.univ.image u) → ℝ) → EuclideanSpace ℝ (Fin 3)} (hu : W.IsListing u)
    (hp : W.carrier p ⊆ Finset.univ.image u) (hreg : W.IsRegularAt φ p)
    (hG : W.IsModelAt φ _ p G) :
    stdBasis.det (fun i => fderiv ℝ G (W.wt _ p) (edge _ u i)) ≠ 0 := by
  obtain ⟨G', hG', hli⟩ := exists_frame hu hp hreg
  rw [funext fun i => hG.fderiv_eq hu hp hG' i]
  exact det_ne_zero_of_linearIndependent hli

/-- Near a point a regular map gives a listing at it frames of one sign. -/
theorem eventually_isPositiveAt_iff (hu : W.IsListing u)
    (hp : W.carrier p ⊆ Finset.univ.image u) (hreg : W.IsRegularAt φ p) :
    ∀ᶠ q in 𝓝 p, W.carrier q ⊆ Finset.univ.image u →
      (W.IsPositiveAt φ q u ↔ W.IsPositiveAt φ p u) := by
  obtain ⟨G, hG, hli⟩ := exists_frame hu hp hreg
  have h0 := det_ne_zero_of_linearIndependent hli
  set D := fun x => stdBasis.det fun i => fderiv ℝ G x (edge (Finset.univ.image u) u i)
  have hD : ContinuousAt D (W.wt (Finset.univ.image u) p) :=
    continuous_stdBasis_det.continuousAt.comp (continuousAt_pi.2 fun i =>
      ((hG.smooth.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
        continuousAt_const)
  have hsign : ∀ᶠ x in 𝓝 (W.wt (Finset.univ.image u) p),
      (0 < D x ↔ 0 < D (W.wt (Finset.univ.image u) p)) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [hD.eventually (eventually_lt_nhds h)] with x hx
      exact iff_of_false hx.not_gt h.not_gt
    · filter_upwards [hD.eventually (eventually_gt_nhds h)] with x hx
      exact iff_of_true hx h
  have hwt := (continuous_wt (W := W) (Finset.univ.image u)).tendsto p
  filter_upwards [hwt.eventually hsign, hwt.eventually hG.smooth.eventually_nhds,
    eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 hG.eq)] with q h1 h2 h3 hq
  rw [(IsModelAt.mk h2 (h3 hq)).isPositiveAt_iff hu hq, hG.isPositiveAt_iff hu hp]
  exact h1

end Weights

namespace VertexMaps

open Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] {W : Weights M V}
  (P : VertexMaps W)

/-- The linear map of a vertex gives a listing at it the frame of its values. -/
theorem isPositiveAt_linearMapAt_iff {u : Fin 4 → V} (hu : W.IsListing u) {v : V}
    (hv : v ∈ Finset.univ.image u) {p : M} (hp : W.carrier p ⊆ Finset.univ.image u) :
    W.IsPositiveAt (W.linearMapAt (P.pos v) v) p u ↔
      0 < stdBasis.det fun i => P.pos v (u i.succ) - P.pos v (u 0) := by
  classical
  let G : (↥(Finset.univ.image u) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ k : ↥(Finset.univ.image u),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(Finset.univ.image u) => ℝ) k).smulRight
        (P.pos v k)
  have hG : ∀ b, G b = ∑ k, b k • P.pos v k := fun b => by simp [G]
  have hmodel : W.IsModelAt (W.linearMapAt (P.pos v) v) _ p G :=
    ⟨Eventually.of_forall fun _ => G.contDiff.contDiffAt,
      eventually_nhdsWithin_of_forall fun q hq => by
        rw [linearMapAt_eq _ hu.2 hv hq, hG, ← Finset.sum_coe_sort (Finset.univ.image u)]
        rfl⟩
  rw [hmodel.isPositiveAt_iff hu hp]
  have hd : ∀ i, fderiv ℝ G (W.wt _ p) (edge _ u i) = P.pos v (u i.succ) - P.pos v (u 0) := by
    intro i
    rw [G.fderiv, hG]
    simp only [edge, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_coe_sort (Finset.univ.image u)
      fun k => if k = u i.succ then P.pos v k else 0,
      Finset.sum_coe_sort (Finset.univ.image u) fun k => if k = u 0 then P.pos v k else 0,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_image_of_mem u (Finset.mem_univ _)),
      if_pos (Finset.mem_image_of_mem u (Finset.mem_univ _))]
  rw [funext hd]

end VertexMaps

namespace Weights

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type*} [DecidableEq V] {W : Weights M V}
  {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {p : M}

omit [DecidableEq V] in
/-- Two charts of the atlas differ by an injective differential, which carries models to models. -/
theorem exists_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), Injective L ∧
      HasFDerivAt (ψ ∘ φ.symm) L (φ p) ∧
      ∀ (t : Finset V) (G : (t → ℝ) → EuclideanSpace ℝ (Fin 3)), W.carrier p ⊆ t →
        W.IsModelAt φ t p G → ∃ G', W.IsModelAt ψ t p G' ∧
          fderiv ℝ G' (W.wt t p) = L.comp (fderiv ℝ G (W.wt t p)) := by
  obtain ⟨L, hL, hinj⟩ := (isC1Atlas_maximalAtlas (n := 3)).strict_change φ hφ ψ hψ p hpφ hpψ
  refine ⟨L, hinj, hL.hasFDerivAt, fun t G hp hG => ?_⟩
  have hC := (mem_groupoid_of_pregroupoid.1
    (IsManifold.compatible_of_mem_maximalAtlas hφ hψ)).1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq] at hC
  have hp0 : G (W.wt t p) = φ p := (hG.eq.self_of_nhdsWithin hp).symm
  have hO : G (W.wt t p) ∈ (φ.symm.trans ψ).source := by
    rw [hp0]
    exact ⟨φ.map_source hpφ, show φ.symm (φ p) ∈ ψ.source by rwa [φ.left_inv hpφ]⟩
  refine ⟨(ψ ∘ φ.symm) ∘ G, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hG.smooth, hG.smooth.self_of_nhds.continuousAt.preimage_mem_nhds
      ((φ.symm.trans ψ).open_source.mem_nhds hO)] with x hx hxO
    exact (hC.contDiffAt ((φ.symm.trans ψ).open_source.mem_nhds hxO)).comp x hx
  · filter_upwards [hG.eq, nhdsWithin_le_nhds (φ.open_source.mem_nhds hpφ)] with q hq hqs
    simp only [Function.comp_apply, ← hq, φ.left_inv hqs]
  · exact (((hp0.symm ▸ hL.hasFDerivAt : HasFDerivAt (ψ ∘ φ.symm) L (G (W.wt t p)))).comp _
      (hG.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv

omit [DecidableEq V] in
/-- With one regular chart at a point all charts of the atlas are regular there. -/
theorem IsRegularAt.of_mem_maximalAtlas (hreg : W.IsRegularAt φ p)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) : W.IsRegularAt ψ p := fun t ht hc hp => by
  obtain ⟨G, h1, hinj, h2⟩ := hreg t ht hc hp
  obtain ⟨L, hL, -, hmodel⟩ := exists_change (W := W) hφ hψ hpφ hpψ
  obtain ⟨G', hG', hd⟩ := hmodel t G hp ⟨h1, h2⟩
  refine ⟨G', hG'.smooth, fun d hd0 h0 => hinj d hd0 (hL ?_), hG'.eq⟩
  rw [hd, ContinuousLinearMap.comp_apply] at h0
  rw [h0, map_zero]

/-- Changing the chart changes all signs by that of the determinant of the change. -/
theorem exists_det_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source)
    (hreg : W.IsRegularAt φ p) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), Injective L ∧
      HasFDerivAt (ψ ∘ φ.symm) L (φ p) ∧
      ∀ u, W.IsListing u → W.carrier p ⊆ Finset.univ.image u →
        (W.IsPositiveAt ψ p u ↔
          (W.IsPositiveAt φ p u ↔ 0 < LinearMap.det L.toLinearMap)) := by
  obtain ⟨L, hL, hderiv, hmodel⟩ := exists_change (W := W) hφ hψ hpφ hpψ
  refine ⟨L, hL, hderiv, fun u hu hp => ?_⟩
  obtain ⟨G, hG, hli⟩ := exists_frame hu hp hreg
  obtain ⟨G', hG', hd⟩ := hmodel _ G hp hG
  have hne := det_ne_zero_of_linearIndependent hli
  have hne' := hG'.det_ne_zero hu hp (hreg.of_mem_maximalAtlas hφ hψ hpφ hpψ)
  have hmul : stdBasis.det (fun i => fderiv ℝ G' (W.wt _ p) (edge _ u i)) =
      LinearMap.det L.toLinearMap * stdBasis.det fun i => fderiv ℝ G (W.wt _ p) (edge _ u i) := by
    rw [← Basis.det_comp, hd]
    rfl
  rw [hG'.isPositiveAt_iff hu hp, hG.isPositiveAt_iff hu hp, hmul]
  rw [hmul] at hne'
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hne') with hl | hl
  · simp only [hl.not_gt, iff_false]
    exact ⟨fun h hD => h.not_gt (mul_neg_of_neg_of_pos hl hD),
      fun h => mul_pos_of_neg_of_neg hl ((not_lt.1 h).lt_of_ne hne)⟩
  · simp only [hl, iff_true]
    exact mul_pos_iff_of_pos_left hl

/-- Whether two listings follow their signs alike does not depend on the chart. -/
theorem agree_iff (pos : (Fin 4 → V) → Prop) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source)
    (hreg : W.IsRegularAt φ p) {u u' : Fin 4 → V} (hu : W.IsListing u)
    (hp : W.carrier p ⊆ Finset.univ.image u) (hu' : W.IsListing u')
    (hp' : W.carrier p ⊆ Finset.univ.image u') :
    ((W.IsPositiveAt ψ p u ↔ pos u) ↔ (W.IsPositiveAt ψ p u' ↔ pos u')) ↔
      ((W.IsPositiveAt φ p u ↔ pos u) ↔ (W.IsPositiveAt φ p u' ↔ pos u')) := by
  obtain ⟨L, -, -, hsign⟩ := exists_det_change hφ hψ hpφ hpψ hreg
  rw [hsign u hu hp, hsign u' hu' hp']
  generalize W.IsPositiveAt φ p u = a, W.IsPositiveAt φ p u' = b,
    (0 < LinearMap.det L.toLinearMap) = c, pos u = q, pos u' = q'
  by_cases hc : c
  · simp only [hc, iff_true]
  · simp only [hc, iff_false]
    tauto

end Weights

namespace VertexMaps

open Weights

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type*} [DecidableEq V] {W : Weights M V}

/-- All listings at a point follow their signs alike. -/
theorem agree_chartAt (P : VertexMaps W) (pos : (Fin 4 → V) → Prop)
    (hpos : ∀ u, W.IsListing u → ∀ v ∈ Finset.univ.image u,
      (pos u ↔ 0 < stdBasis.det fun i => P.pos v (u i.succ) - P.pos v (u 0)))
    (hreg : ∀ p, W.IsRegularAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) p)
    (hvert : ∀ v p, W.carrier p = {v} →
      ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, p ∈ φ.source ∧ ⇑φ = W.linearMapAt (P.pos v) v)
    {p : M} {u u' : Fin 4 → V} (hu : W.IsListing u) (hp : W.carrier p ⊆ Finset.univ.image u)
    (hu' : W.IsListing u') (hp' : W.carrier p ⊆ Finset.univ.image u') :
    (W.IsPositiveAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) p u ↔ pos u) ↔
      (W.IsPositiveAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) p u' ↔ pos u') := by
  classical
  obtain ⟨v, hv⟩ := W.carrier_nonempty p
  -- the segment to a vertex inside the simplex of the point
  let w : ℝ → V → ℝ := fun τ k => (1 - τ) * W.weight k p + if k = v then τ else 0
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ q, ∀ k, W.weight k q = (↑(W.carrier p) : Set V).indicator (w τ) k := fun τ hτ =>
    W.exists_point _ (W.carrier_mem p) (w τ)
      (fun k _ => add_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) (W.weight_nonneg k p))
        (by split_ifs; exacts [hτ.1, le_rfl]))
      (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, W.sum_carrier, Finset.sum_ite_eq',
          if_pos hv]
        ring)
  have : Nonempty M := ⟨p⟩
  choose! c hc using hseg
  have hcar : ∀ τ ∈ Icc (0 : ℝ) 1, W.carrier (c τ) ⊆ W.carrier p := fun τ hτ k hk => by
    by_contra hkp
    have h := W.mem_carrier.1 hk
    rw [hc τ hτ k, indicator_of_notMem fun h => hkp (Finset.mem_coe.1 h)] at h
    exact lt_irrefl _ h
  have hcont : ∀ τ₀ ∈ Icc (0 : ℝ) 1, Tendsto c (𝓝[Icc (0 : ℝ) 1] τ₀) (𝓝 (c τ₀)) := by
    intro τ₀ hτ₀
    refine (tendsto_of_wt (W.carrier_mem p) (hcar τ₀ hτ₀)
      (eventually_nhdsWithin_of_forall fun τ hτ => hcar τ hτ) ?_).mono_right nhdsWithin_le_nhds
    refine tendsto_pi_nhds.2 fun k => ?_
    have hk : ∀ τ ∈ Icc (0 : ℝ) 1, W.weight k (c τ) = w τ k := fun τ hτ => by
      rw [hc τ hτ k, indicator_of_mem (Finset.mem_coe.2 k.2)]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun τ hτ => (hk τ hτ).symm) ?_
    show Tendsto _ _ (𝓝 (W.weight k (c τ₀)))
    rw [hk τ₀ hτ₀]
    refine (Continuous.tendsto ?_ τ₀).mono_left nhdsWithin_le_nhds
    simp only [w]
    split_ifs <;> fun_prop
  let A : ℝ → Prop := fun τ =>
    (W.IsPositiveAt (chartAt (EuclideanSpace ℝ (Fin 3)) (c τ)) (c τ) u ↔ pos u) ↔
      (W.IsPositiveAt (chartAt (EuclideanSpace ℝ (Fin 3)) (c τ)) (c τ) u' ↔ pos u')
  let f : ℝ → ℕ := fun τ => if A τ then 1 else 0
  have hf : ContinuousOn f (Icc 0 1) := by
    intro τ₀ hτ₀
    set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (c τ₀)
    have hφ := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞)
      (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) (c τ₀))
    have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, A τ ↔ A τ₀ := by
      filter_upwards [self_mem_nhdsWithin,
        (hcont τ₀ hτ₀).eventually (φ.open_source.mem_nhds (mem_chart_source _ (c τ₀))),
        (hcont τ₀ hτ₀).eventually
          (eventually_isPositiveAt_iff hu ((hcar τ₀ hτ₀).trans hp) (hreg (c τ₀))),
        (hcont τ₀ hτ₀).eventually
          (eventually_isPositiveAt_iff hu' ((hcar τ₀ hτ₀).trans hp') (hreg (c τ₀)))]
        with τ hτ hs h1 h2
      have hψ := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞)
        (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) (c τ))
      have h := agree_iff pos hψ hφ (mem_chart_source _ (c τ)) hs (hreg (c τ)) hu
        ((hcar τ hτ).trans hp) hu' ((hcar τ hτ).trans hp')
      rw [h1 ((hcar τ hτ).trans hp), h2 ((hcar τ hτ).trans hp')] at h
      exact h.symm
    refine Tendsto.congr' (hev.mono fun τ h => ?_) tendsto_const_nhds
    simp only [f, h]
  have h01 := isPreconnected_Icc.constant hf (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  have hc0 : c 0 = p := W.eq_of_weight _ _ fun k => by
    rw [hc 0 (left_mem_Icc.2 zero_le_one) k]
    by_cases hk : k ∈ W.carrier p
    · rw [indicator_of_mem (Finset.mem_coe.2 hk)]
      simp [w]
    · rw [indicator_of_notMem fun h => hk (Finset.mem_coe.1 h), weight_eq_zero hk]
  have hA1 : A 1 := by
    have hc1 : W.carrier (c 1) = {v} := by
      ext k
      rw [W.mem_carrier, hc 1 (right_mem_Icc.2 zero_le_one) k, Finset.mem_singleton]
      by_cases hk : k ∈ W.carrier p
      · rw [indicator_of_mem (Finset.mem_coe.2 hk)]
        by_cases hkv : k = v <;> simp [w, hkv]
      · rw [indicator_of_notMem fun h => hk (Finset.mem_coe.1 h)]
        exact iff_of_false (lt_irrefl _) fun e => hk (by rw [e]; exact hv)
    obtain ⟨φ, hφ, hφp, hφf⟩ := hvert v (c 1) hc1
    have hsub : ∀ {u : Fin 4 → V}, W.carrier p ⊆ Finset.univ.image u →
        W.carrier (c 1) ⊆ Finset.univ.image u := fun h =>
      (hcar 1 (right_mem_Icc.2 zero_le_one)).trans h
    have hval : ∀ {u : Fin 4 → V}, W.IsListing u → W.carrier p ⊆ Finset.univ.image u →
        (W.IsPositiveAt φ (c 1) u ↔ pos u) := fun {u} hu h => by
      rw [hφf, P.isPositiveAt_linearMapAt_iff hu (h hv) (hsub h), hpos u hu v (h hv)]
    show _ ↔ _
    rw [agree_iff pos (IsManifold.subset_maximalAtlas hφ)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (c 1))) hφp (mem_chart_source _ (c 1))
      (by rw [hφf]; exact P.isRegularAt_linearMapAt (by
        rw [Weights.openStar, mem_ofPred_eq, hc1])) hu (hsub hp) hu' (hsub hp')]
    exact iff_of_true (hval hu hp) (hval hu' hp')
  have hA0 : A 0 := by
    simp only [f, if_pos hA1] at h01
    by_contra h
    rw [if_neg h] at h01
    exact zero_ne_one h01
  simpa only [A, hc0] using hA0

/-- A choice of the two orientations of space at the points, constant under the changes of charts
of positive determinant and flipped by the others, is one in the sense of tangent spaces. -/
theorem exists_tangentEquiv {x x₀ : M} (s : M → Prop) [DecidablePred s]
    (o₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))))
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL : Injective L)
    (hderiv : HasFDerivAt
      (chartAt (EuclideanSpace ℝ (Fin 3)) x₀ ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm) L
      (chartAt (EuclideanSpace ℝ (Fin 3)) x x))
    (hsign : 0 < LinearMap.det L.toLinearMap ↔ (s x ↔ s x₀)) :
    ∃ A : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) x₀,
      (∀ v, A v = tangentCoordChange (𝓡 3) x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
          (if s x then o₀ else -o₀) = if s x₀ then o₀ else -o₀ := by
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hL rfl
  have hA : A.toLinearMap = L.toLinearMap := LinearEquiv.coe_ofInjectiveOfFinrankEq _ _ _
  have hcoord : ∀ z, A z = tangentCoordChange (𝓡 3) x x₀ x z := fun z => by
    rw [show A z = L z from LinearMap.congr_fun hA z,
      show tangentCoordChange (𝓡 3) x x₀ x =
        fderivWithin ℝ (extChartAt (𝓡 3) x₀ ∘ (extChartAt (𝓡 3) x).symm) (range (𝓡 3))
          (extChartAt (𝓡 3) x x) from rfl]
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, range_id,
      fderivWithin_univ, id_eq, Function.comp_apply, hderiv.fderiv]
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Fintype.card_fin _
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := A.isUnit_det'.ne_zero
  rw [← hA] at hsign
  have hmap : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      (if s x then o₀ else -o₀) = if s x₀ then o₀ else -o₀ := by
    rcases lt_or_gt_of_ne hdet with hd | hd
    · rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ A hcard).2 hd]
      have := hsign.not.1 hd.not_gt
      by_cases h₁ : s x <;> by_cases h₂ : s x₀
      · exact absurd (iff_of_true h₁ h₂) this
      · rw [if_pos h₁, if_neg h₂]
      · rw [if_neg h₁, if_pos h₂]
        exact neg_neg o₀
      · exact absurd (iff_of_false h₁ h₂) this
    · rw [(_root_.Orientation.map_eq_iff_det_pos _ A hcard).2 hd]
      have := hsign.1 hd
      split_ifs <;> tauto
  exact ⟨A, hcoord, hmap⟩

/-- A basis of space has the standard orientation or its opposite, by the sign of its
determinant. -/
theorem orientation_reindex_eq_ite (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      if 0 < stdBasis.det b then
        (stdBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation
      else -(stdBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
  have hiff : (stdBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation ↔
        0 < stdBasis.det b := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.coe_reindex,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rcases Basis.orientation_eq_or_eq_neg
      (stdBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation with h | h
  · rw [if_pos (hiff.1 h.symm), h]
  · rw [if_neg fun hp => Module.Ray.ne_neg_self _ ((hiff.2 hp).trans h), h]

/-- Signs of the listings that agree with the vertex maps orient a smooth structure with charts
regular on the closed tetrahedra: at every point each listing gives a frame of its sign. -/
theorem exists_listedOrientation (P : VertexMaps W) (pos : (Fin 4 → V) → Prop) [DecidablePred pos]
    (hpos : ∀ u, W.IsListing u → ∀ v ∈ Finset.univ.image u,
      (pos u ↔ 0 < stdBasis.det fun i => P.pos v (u i.succ) - P.pos v (u 0)))
    (hreg : ∀ p : M, ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, p ∈ φ.source ∧ W.IsRegularAt φ p)
    (hvert : ∀ v p, W.carrier p = {v} →
      ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, p ∈ φ.source ∧ ⇑φ = W.linearMapAt (P.pos v) v) :
    ∃ o : Manifold.Orientation (𝓡 3) M, ∀ (p : M) (u : Fin 4 → V), W.IsListing u →
      W.carrier p ⊆ Finset.univ.image u → ∀ G,
        W.IsModelAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) (Finset.univ.image u) p G →
        ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
          (∀ i, b i = fderiv ℝ G (W.wt _ p)
            (edge _ u (Fin.cast finrank_euclideanSpace_fin i))) ∧
          b.orientation = if pos u then o.toFun p else -o.toFun p := by
  classical
  have hreg' : ∀ p, W.IsRegularAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) p := fun p => by
    obtain ⟨φ, hφ, hp, h⟩ := hreg p
    exact h.of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ p)) hp (mem_chart_source _ p)
  have hlist : ∀ p, ∃ u, W.IsListing u ∧ W.carrier p ⊆ Finset.univ.image u := fun p => by
    obtain ⟨t, ht, hpt, hc⟩ := P.exists_tetrahedron (W.carrier_mem p)
    let e := t.equivFinOfCardEq hc
    have himg : Finset.univ.image (Subtype.val ∘ e.symm) = t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
    exact ⟨_, ⟨Subtype.val_injective.comp e.symm.injective, by rw [himg]; exact ht⟩,
      by rw [himg]; exact hpt⟩
  choose U hU hUp using hlist
  let s : M → Prop := fun p =>
    W.IsPositiveAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) p (U p) ↔ pos (U p)
  have hs : ∀ p u, W.IsListing u → W.carrier p ⊆ Finset.univ.image u →
      (s p ↔ (W.IsPositiveAt (chartAt (EuclideanSpace ℝ (Fin 3)) p) p u ↔ pos u)) :=
    fun p u hu hp => P.agree_chartAt pos hpos hreg' hvert (hU p) (hUp p) hu hp
  let e₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    (stdBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation
  refine ⟨⟨fun x => if s x then e₀ else -e₀, fun x₀ => ?_⟩, fun p u hu hp G hG => ?_⟩
  · obtain ⟨v, hv⟩ := W.carrier_nonempty x₀
    have hfin : {u : Fin 4 → V | W.IsListing u ∧ W.carrier x₀ ⊆ Finset.univ.image u}.Finite :=
      (Fintype.piFinset fun _ : Fin 4 => W.nbr v).finite_toSet.subset fun u hu =>
        Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
          subset_nbr hu.1.2 (hu.2 hv) (Finset.mem_image_of_mem u (Finset.mem_univ i)))
    filter_upwards [openStar_carrier_mem_nhds (W := W) x₀,
      (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).open_source.mem_nhds (mem_chart_source _ x₀),
      hfin.eventually_all.2 fun u hu => eventually_isPositiveAt_iff hu.1 hu.2 (hreg' x₀)]
      with x hxs hx hsign
    obtain ⟨L, hL, hderiv, hchange⟩ := exists_det_change
      (IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞)
        (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x₀))
      (mem_chart_source _ x) hx (hreg' x)
    have hu₀ : W.carrier x₀ ⊆ Finset.univ.image (U x) :=
      (show _ ⊆ W.carrier x from hxs).trans (hUp x)
    refine exists_tangentEquiv s e₀ hL hderiv ?_
    have h1 := hchange (U x) (hU x) (hUp x)
    have h2 := hsign (U x) ⟨hU x, hu₀⟩ (hUp x)
    have h3 := hs x₀ (U x) (hU x) hu₀
    rw [← h2, h1] at h3
    rw [h3]
    simp only [s]
    generalize W.IsPositiveAt _ x (U x) = a, (0 < LinearMap.det L.toLinearMap) = c, pos (U x) = q
    by_cases hc : c <;> by_cases ha : a <;> by_cases hq : q <;> simp [hc, ha, hq]
  · obtain ⟨G₁, hG₁, hli⟩ := exists_frame hu hp (hreg' p)
    rw [funext fun i => hG₁.fderiv_eq hu hp hG i] at hli
    let b' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb' : ⇑b' = fun i => fderiv ℝ G (W.wt _ p) (edge _ u i) :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have hor : (b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        if pos u then (if s p then e₀ else -e₀) else -(if s p then e₀ else -e₀) := by
      rw [orientation_reindex_eq_ite, hb', if_congr (hG.isPositiveAt_iff hu hp).symm rfl rfl]
      have := hs p u hu hp
      split_ifs <;> first | rfl | exact (neg_neg e₀).symm | tauto
    have hb : ∀ i, b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) i =
        fderiv ℝ G (W.wt _ p) (edge _ u (Fin.cast finrank_euclideanSpace_fin i)) := fun i => by
      rw [Basis.reindex_apply, hb']
      rfl
    exact ⟨b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm), hb, hor⟩

end VertexMaps

end Manifold3
