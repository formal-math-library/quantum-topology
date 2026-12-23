import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Triangulated spaces through their barycentric weights, and vertex maps

A triangulated space is handled by the barycentric weights of its points, so that no ambient
vector space is needed.  A family of vertex maps gives for each vertex a map linear in the weights
and injective on the open star of the vertex.  In a 3-manifold these maps are charts, so each
simplex has at most four vertices and lies in a tetrahedron.

## Main definitions

* `Manifold3.Weights`: barycentric weights on a space.
* `Manifold3.VertexMaps`: vertex maps injective on the open stars.

## Main results

* `Manifold3.VertexMaps.card_le_four`
* `Manifold3.VertexMaps.exists_tetrahedron`
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

/-- Barycentric weights on a space: continuous functions indexed by the vertices, which identify
the points with the weights supported in the simplices of a locally finite complex. -/
structure Weights (M : Type*) [TopologicalSpace M] (V : Type*) where
  /-- The simplices. -/
  faces : Set (Finset V)
  /-- A simplex has a vertex. -/
  nonempty : ∀ s ∈ faces, s.Nonempty
  /-- A part of a simplex is a simplex. -/
  mono : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces
  /-- The weight of a point at a vertex. -/
  weight : V → M → ℝ
  /-- The weights are continuous. -/
  continuous_weight : ∀ v, Continuous (weight v)
  /-- The weights are not negative. -/
  weight_nonneg : ∀ v p, 0 ≤ weight v p
  /-- The vertices at which a point has positive weight. -/
  carrier : M → Finset V
  /-- The carrier consists of the vertices of positive weight. -/
  mem_carrier : ∀ {v p}, v ∈ carrier p ↔ 0 < weight v p
  /-- The carrier is a simplex. -/
  carrier_mem : ∀ p, carrier p ∈ faces
  /-- The weights add up to one. -/
  sum_carrier : ∀ p, ∑ v ∈ carrier p, weight v p = 1
  /-- The weights determine the point. -/
  eq_of_weight : ∀ p q, (∀ v, weight v p = weight v q) → p = q
  /-- All weights supported in a simplex are those of a point. -/
  exists_point : ∀ s ∈ faces, ∀ w : V → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
    ∃ p, ∀ v, weight v p = (↑s : Set V).indicator w v
  /-- A vertex is on finitely many simplices. -/
  finite_star : ∀ v, {s ∈ faces | v ∈ s}.Finite
  /-- The closed simplices are compact. -/
  isCompact_face : ∀ s ∈ faces, IsCompact {p | carrier p ⊆ s}

namespace Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} (W : Weights M V)

/-- The points of a closed simplex. -/
def closedFace (s : Finset V) : Set M := {p | W.carrier p ⊆ s}

/-- The points with positive weight at each vertex of a simplex. -/
def openStar (s : Finset V) : Set M := {p | s ⊆ W.carrier p}

/-- The weights of a point at the vertices of a simplex. -/
def wt (t : Finset V) (p : M) : t → ℝ := fun u => W.weight u p

variable {W} {s t : Finset V} {p q : M} {v : V}

theorem mem_closedFace : p ∈ W.closedFace s ↔ W.carrier p ⊆ s := Iff.rfl

theorem mem_openStar : p ∈ W.openStar s ↔ ∀ v ∈ s, 0 < W.weight v p :=
  ⟨fun h _ hv => W.mem_carrier.1 (h hv), fun h v hv => W.mem_carrier.2 (h v hv)⟩

theorem mem_openStar_singleton : p ∈ W.openStar {v} ↔ 0 < W.weight v p := by
  simp [mem_openStar]

theorem weight_eq_zero (hv : v ∉ W.carrier p) : W.weight v p = 0 :=
  le_antisymm (not_lt.1 fun h => hv (W.mem_carrier.2 h)) (W.weight_nonneg v p)

theorem sum_eq_one (hp : W.carrier p ⊆ s) : ∑ v ∈ s, W.weight v p = 1 := by
  rw [← Finset.sum_subset hp fun v _ hv => weight_eq_zero hv, W.sum_carrier]

theorem weight_le_one (v : V) (p : M) : W.weight v p ≤ 1 := by
  by_cases hv : v ∈ W.carrier p
  · rw [← W.sum_carrier p]
    exact Finset.single_le_sum (fun u _ => W.weight_nonneg u p) hv
  · rw [weight_eq_zero hv]
    exact zero_le_one

theorem sum_wt (hp : p ∈ W.closedFace t) : ∑ u, W.wt t p u = 1 := by
  rw [show (∑ u, W.wt t p u) = ∑ u : t, W.weight u p from rfl,
    Finset.sum_coe_sort t fun u => W.weight u p]
  exact sum_eq_one hp

theorem continuous_wt (t : Finset V) : Continuous (W.wt t) :=
  continuous_pi fun u => W.continuous_weight u

theorem wt_injOn (t : Finset V) : InjOn (W.wt t) (W.closedFace t) := fun p hp q hq h =>
  W.eq_of_weight p q fun v => by
    by_cases hv : v ∈ t
    · exact congrFun h ⟨v, hv⟩
    · rw [weight_eq_zero fun h' => hv (hp h'), weight_eq_zero fun h' => hv (hq h')]

theorem isOpen_openStar (s : Finset V) : IsOpen (W.openStar s) := by
  have h : W.openStar s = ⋂ v ∈ s, {p | 0 < W.weight v p} := by
    ext p
    simp [mem_openStar]
  exact h ▸ isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (W.continuous_weight v)

theorem isClosed_closedFace (s : Finset V) : IsClosed (W.closedFace s) := by
  have h : W.closedFace s = ⋂ v ∈ (↑s : Set V)ᶜ, {p | W.weight v p ≤ 0} := by
    ext p
    simp only [mem_iInter₂, mem_compl_iff, Finset.mem_coe, mem_ofPred_eq, mem_closedFace]
    exact ⟨fun h v hv => (weight_eq_zero fun h' => hv (h h')).le,
      fun h v hv => by_contra fun hvs => (h v hvs).not_gt (W.mem_carrier.1 hv)⟩
  exact h ▸ isClosed_biInter fun v _ => isClosed_le (W.continuous_weight v) continuous_const

theorem carrier_nonempty (p : M) : (W.carrier p).Nonempty := W.nonempty _ (W.carrier_mem p)

/-- Convergence in a closed simplex is convergence of the weights. -/
theorem tendsto_of_wt (ht : t ∈ W.faces) (hp : p ∈ W.closedFace t) {ι : Type*} {l : Filter ι}
    {c : ι → M} (hc : ∀ᶠ i in l, c i ∈ W.closedFace t)
    (h : Tendsto (fun i => W.wt t (c i)) l (𝓝 (W.wt t p))) :
    Tendsto c l (𝓝[W.closedFace t] p) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hc⟩
  have : CompactSpace (W.closedFace t) := isCompact_iff_compactSpace.1 (W.isCompact_face t ht)
  have hemb : IsEmbedding ((W.closedFace t).domRestrict (W.wt t)) :=
    (((continuous_wt t).comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 (wt_injOn t))).isEmbedding
  classical
  let c' : ι → W.closedFace t := fun i => if hi : c i ∈ W.closedFace t then ⟨c i, hi⟩ else ⟨p, hp⟩
  have hc' : (fun i => (c' i : M)) =ᶠ[l] c := hc.mono fun i hi => by simp [c', hi]
  refine Tendsto.congr' hc' ((continuous_subtype_val.tendsto ⟨p, hp⟩).comp
    (hemb.tendsto_nhds_iff.2 ?_))
  exact h.congr' (hc.mono fun i hi => by simp [c', hi, Set.domRestrict])

/-- The open star of the carrier of a point is a neighbourhood of it. -/
theorem openStar_carrier_mem_nhds (p : M) : W.openStar (W.carrier p) ∈ 𝓝 p :=
  (isOpen_openStar _).mem_nhds (show W.carrier p ⊆ W.carrier p from subset_rfl)

variable (W)

/-- The vertices of the simplices at a vertex. -/
def nbr (v : V) : Finset V := by
  classical exact (W.finite_star v).toFinset.biUnion id

variable {W}

theorem subset_nbr (hs : s ∈ W.faces) (hv : v ∈ s) : s ⊆ W.nbr v := by
  classical
  exact fun u hu =>
    Finset.mem_biUnion.2 ⟨s, (W.finite_star v).mem_toFinset.2 ⟨hs, hv⟩, hu⟩

/-- The map linear in the weights with given values at the vertices near `v`. -/
def linearMapAt (W : Weights M V) {F : Type*} [AddCommGroup F] [Module ℝ F] (P : V → F) (v : V)
    (p : M) : F :=
  ∑ u ∈ W.nbr v, W.weight u p • P u

theorem linearMapAt_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (P : V → F)
    (hs : s ∈ W.faces) (hv : v ∈ s) (hp : W.carrier p ⊆ s) :
    W.linearMapAt P v p = ∑ u ∈ s, W.weight u p • P u :=
  (Finset.sum_subset (subset_nbr hs hv) fun u _ hu => by
    rw [weight_eq_zero fun h => hu (hp h), zero_smul]).symm

theorem linearMapAt_eq_carrier {F : Type*} [AddCommGroup F] [Module ℝ F] (P : V → F)
    (hp : p ∈ W.openStar {v}) :
    W.linearMapAt P v p = ∑ u ∈ W.carrier p, W.weight u p • P u :=
  linearMapAt_eq P (W.carrier_mem p) (hp (Finset.mem_singleton_self v)) subset_rfl

theorem continuous_linearMapAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : V → F)
    (v : V) : Continuous (W.linearMapAt P v) :=
  continuous_finsetSum _ fun u _ => (W.continuous_weight u).smul continuous_const

end Weights

/-- Vertex maps: for each vertex `v` values at the vertices near it whose map linear in the
weights is injective on the open star of `v`. -/
structure VertexMaps {M : Type*} [TopologicalSpace M] {V : Type*} (W : Weights M V) where
  /-- The value of the map of the first vertex at the second. -/
  pos : V → V → EuclideanSpace ℝ (Fin 3)
  /-- The map of a vertex is injective on its open star. -/
  injOn : ∀ v, InjOn (W.linearMapAt (pos v) v) (W.openStar {v})

namespace VertexMaps

open Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {W : Weights M V} (P : VertexMaps W)
  {s : Finset V} {v : V}

/-- On a simplex at `v` the values of the vertex map are affinely independent. -/
theorem eq_zero_of_sum (hs : s ∈ W.faces) (hv : v ∈ s) {d : V → ℝ} (h0 : ∑ u ∈ s, d u = 0)
    (h1 : ∑ u ∈ s, d u • P.pos v u = 0) : ∀ u ∈ s, d u = 0 := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 (W.nonempty s hs)
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ s, ε * |d u| < (s.card : ℝ)⁻¹ := by
    set B := ∑ u ∈ s, |d u|
    refine ⟨(s.card : ℝ)⁻¹ / (B + 1), by positivity, fun u hu => ?_⟩
    have hB : |d u| ≤ B := Finset.single_le_sum (fun k _ => abs_nonneg (d k)) hu
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hw : ∀ δ : ℝ, |δ| = ε → ∀ u ∈ s, 0 < (s.card : ℝ)⁻¹ + δ * d u := fun δ hδ u hu => by
    have := hεd u hu
    rw [← hδ, ← abs_mul] at this
    linarith [neg_abs_le (δ * d u)]
  have hsum : ∀ δ : ℝ, ∑ u ∈ s, ((s.card : ℝ)⁻¹ + δ * d u) = 1 := fun δ => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hpt : ∀ δ : ℝ, |δ| = ε → ∃ p, (∀ u ∈ s, W.weight u p = (s.card : ℝ)⁻¹ + δ * d u) ∧
      p ∈ W.openStar {v} ∧ W.linearMapAt (P.pos v) v p =
        ∑ u ∈ s, (s.card : ℝ)⁻¹ • P.pos v u := by
    intro δ hδ
    obtain ⟨p, hp⟩ := W.exists_point s hs _ (fun u hu => (hw δ hδ u hu).le) (hsum δ)
    have hp' : ∀ u ∈ s, W.weight u p = (s.card : ℝ)⁻¹ + δ * d u := fun u hu => by
      rw [hp u, indicator_of_mem (Finset.mem_coe.2 hu)]
    have hcar : W.carrier p ⊆ s := fun u hu => by
      by_contra hus
      have h := W.mem_carrier.1 hu
      rw [hp u, indicator_of_notMem (fun h => hus (Finset.mem_coe.1 h))] at h
      exact lt_irrefl _ h
    refine ⟨p, hp', mem_openStar_singleton.2 (hp' v hv ▸ hw δ hδ v hv), ?_⟩
    rw [linearMapAt_eq _ hs hv hcar, Finset.sum_congr rfl fun u hu => by
      rw [hp' u hu, add_smul, mul_smul], Finset.sum_add_distrib, ← Finset.smul_sum (r := δ), h1,
      smul_zero, add_zero]
  obtain ⟨p, hp, hpv, hpe⟩ := hpt ε (abs_of_pos hε)
  obtain ⟨q, hq, hqv, hqe⟩ := hpt (-ε) (by rw [abs_neg, abs_of_pos hε])
  obtain rfl := P.injOn v hpv hqv (hpe.trans hqe.symm)
  intro u hu
  have := (hp u hu).symm.trans (hq u hu)
  nlinarith

/-- A simplex has at most four vertices. -/
theorem card_le_four (P : VertexMaps W) (hs : s ∈ W.faces) : s.card ≤ 4 := by
  classical
  obtain ⟨v, hv⟩ := W.nonempty s hs
  let L : (s → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    { toFun := fun d => (∑ u : s, d u • P.pos v u, ∑ u : s, d u)
      map_add' := fun d d' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c d => by simp [mul_smul, Finset.smul_sum, Finset.mul_sum] }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun d hd => funext fun u => ?_
    obtain ⟨h1, h0⟩ := Prod.mk.inj hd
    let d' : V → ℝ := fun u => if hu : u ∈ s then d ⟨u, hu⟩ else 0
    have hd' : ∀ u : s, d' u = d u := fun u => by simp [d']
    rw [← hd' u]
    refine P.eq_zero_of_sum hs hv ?_ ?_ u u.2
    · rw [← Finset.sum_coe_sort s, Finset.sum_congr rfl fun u _ => hd' u]
      exact h0
    · rw [← Finset.sum_coe_sort s, Finset.sum_congr rfl fun u _ => by rw [hd' u]]
      exact h1
  simpa using LinearMap.finrank_le_finrank_of_injective hL

section Manifold

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map of a vertex is a chart on the open star of the vertex. -/
theorem exists_chart [Nonempty M] (v : V) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      e.source = W.openStar {v} ∧ ⇑e = W.linearMapAt (P.pos v) v :=
  Canon.PLSmoothing.exists_openPartialHomeomorph_of_injOn
    (fun x => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M)).symm ▸ mem_univ x)
    (fun y => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)
      (M := EuclideanSpace ℝ (Fin 3))).symm ▸ mem_univ y)
    (isOpen_openStar _) (continuous_linearMapAt _ _).continuousOn (P.injOn v)

/-- The image of an open part of the open star of a vertex is open. -/
theorem isOpen_image (v : V) {U : Set M} (hU : IsOpen U) (hUv : U ⊆ W.openStar {v}) :
    IsOpen (W.linearMapAt (P.pos v) v '' U) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨p, -⟩
  · simp
  have : Nonempty M := ⟨p⟩
  obtain ⟨e, hes, hef⟩ := P.exists_chart v
  exact hef ▸ e.isOpen_image_of_subset_source hU (hes ▸ hUv)

/-- Every simplex lies in a tetrahedron. -/
theorem exists_tetrahedron (P : VertexMaps W) (hs : s ∈ W.faces) :
    ∃ t ∈ W.faces, s ⊆ t ∧ t.card = 4 := by
  classical
  obtain ⟨v, hv⟩ := W.nonempty s hs
  by_contra! hno
  set S : Set (Finset V) := {t ∈ W.faces | v ∈ t ∧ s ⊆ t}
  have hS : S.Finite := (W.finite_star v).subset fun t ht => ⟨ht.1, ht.2.1⟩
  set U := W.openStar s
  obtain ⟨p, hp⟩ := W.exists_point s hs (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by
    simp [(W.nonempty s hs).ne_empty])
  have hpU : p ∈ U := mem_openStar.2 fun u hu => by
    rw [hp u, indicator_of_mem (Finset.mem_coe.2 hu)]
    exact inv_pos.2 (by exact_mod_cast Finset.card_pos.2 (W.nonempty s hs))
  have hUv : U ⊆ W.openStar {v} := fun q hq => Finset.singleton_subset_iff.2 (hq hv)
  have hsub : W.linearMapAt (P.pos v) v '' U ⊆
      ⋃ t ∈ S, (affineSpan ℝ (P.pos v '' (t : Set V)) : Set _) := by
    rintro _ ⟨q, hq, rfl⟩
    refine mem_iUnion₂.2 ⟨W.carrier q, ⟨W.carrier_mem q, hq hv, hq⟩, ?_⟩
    rw [linearMapAt_eq_carrier _ (hUv hq), ← Finset.affineCombination_eq_linear_combination _ _ _
      (W.sum_carrier q)]
    have := affineCombination_mem_affineSpan_image (k := ℝ) (P := EuclideanSpace ℝ (Fin 3))
      (s := W.carrier q) (w := fun u => W.weight u q) (W.sum_carrier q)
      (s' := (W.carrier q : Set V)) (fun u hu hu' => absurd (Finset.mem_coe.2 hu) hu') (P.pos v)
    exact this
  have hnull : MeasureTheory.volume
      (⋃ t ∈ S, (affineSpan ℝ (P.pos v '' (t : Set V)) : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff hS.countable).2 fun t ⟨ht, hvt, hst⟩ => ?_
    refine MeasureTheory.Measure.addHaar_affineSubspace _ _ fun htop => ?_
    have h4 : t.card ≤ 3 := Nat.lt_succ_iff.1 (lt_of_le_of_ne (P.card_le_four ht) (hno t ht hst))
    have hd := finrank_vectorSpan_image_finset_le ℝ (P.pos v) t (n := t.card - 1) (by
      have := Finset.card_pos.2 ⟨v, hvt⟩; omega)
    rw [Finset.coe_image, ← direction_affineSpan, htop, AffineSubspace.direction_top,
      finrank_top, finrank_euclideanSpace_fin] at hd
    omega
  exact ((P.isOpen_image v (isOpen_openStar s) hUv).measure_pos MeasureTheory.volume
    ⟨_, mem_image_of_mem _ hpU⟩).ne' (le_antisymm (hnull ▸ MeasureTheory.measure_mono hsub)
      zero_le)

end Manifold

end VertexMaps

end Manifold3
