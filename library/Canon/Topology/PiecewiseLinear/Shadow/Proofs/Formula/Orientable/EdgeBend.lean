/-
Bending the edges of a graph in the cube.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.EdgeReplacement
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.TriangleMove
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.CubeMotion
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bending edges

A graph in the open cube is moved by PL bijections of space that keep the cube.  An edge that runs
along an arc in the direction of its parameter is cut, or bent across a triangle, and the two new
edges run along the arc in the same direction.

## Main definitions

* `HandleCalculus.Shadow.IsMovedGraph`: a graph carried by a motion of the cube.
* `HandleCalculus.Shadow.IsArcEdge`: a segment along a moved arc, in its direction.

## Main results

* `HandleCalculus.Shadow.IsMovedGraph.subdivide`, `HandleCalculus.Shadow.IsMovedGraph.bend`.
-/

noncomputable section

open Set Geometry
open Canon (IsPiecewiseAffineOn)

namespace HandleCalculus.Shadow

/-- The graph `T` is the image of `Γ` by the PL bijection `H` of space, which keeps the closed and
the open cube. -/
structure IsMovedGraph (Γ : Set (Fin 3 → ℝ)) (H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ))
    (T : SimplicialComplex ℝ (Fin 3 → ℝ)) : Prop where
  /-- The motion is piecewise affine. -/
  isPiecewiseAffineOn : IsPiecewiseAffineOn H univ
  /-- So is its inverse. -/
  isPiecewiseAffineOn_symm : IsPiecewiseAffineOn H.symm univ
  /-- The closed cube is kept. -/
  norm_le : ∀ x, ‖H x‖ ≤ 1 ↔ ‖x‖ ≤ 1
  /-- The open cube is kept. -/
  norm_lt : ∀ x, ‖H x‖ < 1 ↔ ‖x‖ < 1
  /-- The result is a graph. -/
  graph : IsBivalentOrTrivalent T
  /-- It is the moved graph. -/
  space_eq : T.space = H '' Γ

/-- The segment from `x` to `y` lies in the moved arc and its parameter grows from `x` to `y`. -/
def IsArcEdge (a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)) (H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ))
    (x y : Fin 3 → ℝ) : Prop :=
  segment ℝ x y ⊆ H '' a.1 ∧ a.2 (H.symm x) < a.2 (H.symm y)

variable {Γ : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)}
  {T : SimplicialComplex ℝ (Fin 3 → ℝ)} {a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)}
  {x y : Fin 3 → ℝ}

/-- A homeomorphism that fixes all outside the open cube keeps the closed and the open cube. -/
theorem norm_le_and_norm_lt_of_fix {G : (Fin 3 → ℝ) → Fin 3 → ℝ} (hinj : Function.Injective G)
    (hfix : ∀ x, 1 ≤ ‖x‖ → G x = x) (x : Fin 3 → ℝ) :
    (‖G x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖G x‖ < 1 ↔ ‖x‖ < 1) := by
  rcases le_or_gt 1 ‖x‖ with h | h
  · rw [hfix x h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have : ‖G x‖ < 1 := by
      by_contra! h'
      exact (h.not_ge : ¬1 ≤ ‖x‖) (by rw [← hinj (hfix _ h')]; exact h')
    exact ⟨iff_of_true this.le h.le, iff_of_true this h⟩

/-- A motion after another. -/
theorem IsMovedGraph.trans (h : IsMovedGraph Γ H T) (G : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (hG : IsPiecewiseAffineOn G univ) (hG' : IsPiecewiseAffineOn G.symm univ)
    (hcube : ∀ x, (‖G x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖G x‖ < 1 ↔ ‖x‖ < 1))
    {T' : SimplicialComplex ℝ (Fin 3 → ℝ)} (hT' : IsBivalentOrTrivalent T')
    (hspace : T'.space = G '' T.space) : IsMovedGraph Γ (H.trans G.toEquiv) T' where
  isPiecewiseAffineOn := hG.comp h.isPiecewiseAffineOn (mapsTo_univ _ _)
  isPiecewiseAffineOn_symm := h.isPiecewiseAffineOn_symm.comp hG' (mapsTo_univ _ _)
  norm_le x := ((hcube (H x)).1).trans (h.norm_le x)
  norm_lt x := ((hcube (H x)).2).trans (h.norm_lt x)
  graph := hT'
  space_eq := by rw [hspace, h.space_eq, image_image]; rfl

/-- A motion carries arc edges that it maps affinely. -/
theorem IsArcEdge.map (hd : IsArcEdge a H x y) (G : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (hxy : segment ℝ (G x) (G y) ⊆ G '' segment ℝ x y) :
    IsArcEdge a (H.trans G.toEquiv) (G x) (G y) := by
  refine ⟨fun z hz => ?_, by simpa using hd.2⟩
  obtain ⟨w, hw, rfl⟩ := hxy hz
  obtain ⟨v, hv, rfl⟩ := hd.1 hw
  exact ⟨v, hv, rfl⟩

/-- Along an arc edge the parameter grows strictly. -/
theorem IsArcEdge.strictMonoOn (hd : IsArcEdge a H x y)
    (hH : IsPiecewiseAffineOn H.symm univ) (hcont : ContinuousOn a.2 a.1)
    (hinj : InjOn a.2 a.1) :
    StrictMonoOn (fun r => a.2 (H.symm (AffineMap.lineMap x y r))) (Icc (0 : ℝ) 1) := by
  have hmem : MapsTo (fun r => H.symm (AffineMap.lineMap x y r)) (Icc (0 : ℝ) 1) a.1 := by
    intro r hr
    obtain ⟨v, hv, e⟩ := hd.1 (segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ hr)
    show H.symm (AffineMap.lineMap x y r) ∈ a.1
    rwa [← e, H.symm_apply_apply]
  refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by simpa using hd.2.le) ?_ ?_
  · exact hcont.comp ((continuousOn_univ.1 hH.1).comp (by fun_prop)).continuousOn hmem
  · intro r hr r' hr' e
    exact AffineMap.lineMap_injective ℝ (fun e' => hd.2.ne (by rw [e']))
      (H.symm.injective (hinj (hmem hr) (hmem hr') e))

/-- An arc edge is cut at an inner point. -/
theorem IsArcEdge.split (hd : IsArcEdge a H x y) (hH : IsPiecewiseAffineOn H.symm univ)
    (hcont : ContinuousOn a.2 a.1) (hinj : InjOn a.2 a.1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsArcEdge a H x (AffineMap.lineMap x y r) ∧ IsArcEdge a H (AffineMap.lineMap x y r) y := by
  have hz : AffineMap.lineMap x y r ∈ segment ℝ x y :=
    segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ ⟨hr.1.le, hr.2.le⟩
  have hm := hd.strictMonoOn hH hcont hinj
  refine ⟨⟨((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz).trans hd.1, ?_⟩,
    ⟨((convex_segment x y).segment_subset hz (right_mem_segment ℝ x y)).trans hd.1, ?_⟩⟩
  · simpa using hm ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
  · simpa using hm ⟨hr.1.le, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2

/-- The two parts of a cut segment. -/
theorem segment_union_segment_lineMap {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (x y : Fin 3 → ℝ) :
    segment ℝ x (AffineMap.lineMap x y r) ∪ segment ℝ (AffineMap.lineMap x y r) y =
      segment ℝ x y := by
  have hz : AffineMap.lineMap x y r ∈ segment ℝ x y :=
    segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ ⟨hr.1.le, hr.2.le⟩
  refine (union_subset ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz)
    ((convex_segment x y).segment_subset hz (right_mem_segment ℝ x y))).antisymm fun w hw => ?_
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  simp only [segment_eq_image_lineMap, mem_union, mem_image]
  rcases le_total t r with h | h
  · refine Or.inl ⟨t / r, ⟨div_nonneg ht.1 hr.1.le, (div_le_one hr.1).2 h⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    match_scalars <;> field_simp [hr.1.ne']
    ring
  · refine Or.inr ⟨(t - r) / (1 - r), ⟨div_nonneg (by linarith) (by linarith [hr.2]),
      (div_le_one (by linarith [hr.2])).2 (by linarith [ht.2])⟩, ?_⟩
    have : (1 : ℝ) - r ≠ 0 := by linarith [hr.2]
    simp only [AffineMap.lineMap_apply_module]
    match_scalars <;> field_simp <;> ring

/-- The edges away from a replaced one, with the two new ones, make up the new space. -/
theorem space_eq_of_replace (hT : IsBivalentOrTrivalent T)
    {T' : SimplicialComplex ℝ (Fin 3 → ℝ)} (hT' : IsBivalentOrTrivalent T') {c : Fin 3 → ℝ}
    (he : {x, y} ∈ T.faces) (hxc : x ≠ c) (hcy : c ≠ y)
    (hfaces : ∀ s, s.card = 2 →
      (s ∈ T'.faces ↔ (s ∈ T.faces ∧ s ≠ {x, y}) ∨ s = {x, c} ∨ s = {c, y}))
    {G : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hfix : ∀ s ∈ T.faces, s.card = 2 → s ≠ {x, y} →
      ∀ z ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)), G z = z)
    (himg : G '' segment ℝ x y = segment ℝ x c ∪ segment ℝ c y) : T'.space = G '' T.space := by
  ext z
  rw [hT'.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hs2, hz⟩
    rcases (hfaces s hs2).1 hs with ⟨hs', hne⟩ | rfl | rfl
    · exact ⟨z, SimplicialComplex.convexHull_subset_space hs' hz, hfix s hs' hs2 hne z hz⟩
    all_goals
      refine image_mono (SimplicialComplex.convexHull_subset_space he) ?_
      rw [Finset.coe_pair, convexHull_pair, himg]
      rw [Finset.coe_pair, convexHull_pair] at hz
    exacts [Or.inl hz, Or.inr hz]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hs2, hw⟩ := hT.mem_space_iff.1 hw
    by_cases hse : s = {x, y}
    · subst hse
      rw [Finset.coe_pair, convexHull_pair] at hw
      rcases himg.subset (mem_image_of_mem G hw) with h | h
      · exact ⟨_, (hfaces _ (Finset.card_pair hxc)).2 (Or.inr (Or.inl rfl)),
          Finset.card_pair hxc, by rwa [Finset.coe_pair, convexHull_pair]⟩
      · exact ⟨_, (hfaces _ (Finset.card_pair hcy)).2 (Or.inr (Or.inr rfl)),
          Finset.card_pair hcy, by rwa [Finset.coe_pair, convexHull_pair]⟩
    · exact ⟨s, (hfaces s hs2).2 (Or.inl ⟨hs, hse⟩), hs2,
        (hfix s hs hs2 hse w hw).symm ▸ hw⟩

/-- An edge meets another in their ends only. -/
theorem inter_segment_subset (he : {x, y} ∈ T.faces) (hxy : x ≠ y) {s : Finset (Fin 3 → ℝ)}
    (hs : s ∈ T.faces) (hs2 : s.card = 2) (hne : s ≠ {x, y}) :
    convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ segment ℝ x y ⊆ {x, y} := by
  rintro z ⟨hzs, hz⟩
  have hz' : z ∈ convexHull ℝ (({x, y} : Finset _) : Set (Fin 3 → ℝ)) := by
    rwa [Finset.coe_pair, convexHull_pair]
  have hi := T.inter_subset_convexHull hs he ⟨hzs, hz'⟩
  rw [← Finset.coe_inter] at hi
  have hlt : (s ∩ {x, y}).card ≤ 1 := by
    by_contra hgt
    have h2 : ({x, y} : Finset (Fin 3 → ℝ)).card = 2 := Finset.card_pair hxy
    exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hlt with h0 | h0
  · simp [Finset.card_eq_zero.1 h0] at hi
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h0
    have hv' : v ∈ ({x, y} : Finset (Fin 3 → ℝ)) :=
      Finset.inter_subset_right (hv ▸ Finset.mem_singleton_self v)
    rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hi
    simpa [hi] using hv'

/-- An edge is cut at an inner point. -/
theorem IsMovedGraph.subdivide (h : IsMovedGraph Γ H T) (he : {x, y} ∈ T.faces) (hxy : x ≠ y)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ T' : SimplicialComplex ℝ (Fin 3 → ℝ), IsMovedGraph Γ H T' ∧ ∀ s, s.card = 2 →
      (s ∈ T'.faces ↔ (s ∈ T.faces ∧ s ≠ {x, y}) ∨ s = {x, AffineMap.lineMap x y r} ∨
        s = {AffineMap.lineMap x y r, y}) := by
  set c := AffineMap.lineMap x y r with hc
  have hcx : c ≠ x := fun e => hr.1.ne'
    (AffineMap.lineMap_injective ℝ hxy (e.trans (AffineMap.lineMap_apply_zero x y).symm))
  have hcy : c ≠ y := fun e => hr.2.ne
    (AffineMap.lineMap_injective ℝ hxy (e.trans (AffineMap.lineMap_apply_one x y).symm))
  have hU := segment_union_segment_lineMap hr x y
  have hbend : segment ℝ x c ∩ segment ℝ c y ⊆ {c} := by
    rintro z ⟨h1, h2⟩
    rw [segment_eq_image_lineMap] at h1 h2
    obtain ⟨s, hs, rfl⟩ := h1
    obtain ⟨t, ht, e⟩ := h2
    rw [hc, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module] at e
    have e' : AffineMap.lineMap x y (r + t * (1 - r)) = AffineMap.lineMap x y (s * r) := by
      simp only [AffineMap.lineMap_apply_module]
      linear_combination (norm := module) e
    have := AffineMap.lineMap_injective ℝ hxy e'
    rw [mem_singleton_iff]
    have hs1 : s = 1 := by nlinarith [hr.1, hr.2, hs.2, ht.1]
    rw [hs1, AffineMap.lineMap_apply_one]
  obtain ⟨T', hT', hfaces⟩ := h.graph.exists_replaceEdge he hxy hcx hcy hbend
    fun s hs hs2 hne => by
      rw [hU]
      exact inter_segment_subset he hxy hs hs2 hne
  refine ⟨T', { h with graph := hT', space_eq := ?_ }, hfaces⟩
  rw [space_eq_of_replace (G := id) h.graph hT' he hcx.symm hcy hfaces
    (fun _ _ _ _ _ _ => rfl) (by rw [image_id, hU]), image_id, h.space_eq]

/-- **An edge is bent across a triangle** that meets the other edges in its ends only. -/
theorem IsMovedGraph.bend (h : IsMovedGraph Γ H T) (hcont : ContinuousOn a.2 a.1)
    (hinj : InjOn a.2 a.1) {c : Fin 3 → ℝ} (he : {x, y} ∈ T.faces) (hd : IsArcEdge a H x y)
    (hind : LinearIndependent ℝ ![y - x, c - x]) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hc : ‖c‖ < 1)
    (hmeet : ∀ s ∈ T.faces, s.card = 2 → s ≠ {x, y} →
      convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ convexHull ℝ {x, y, c} ⊆ {x, y}) :
    ∃ H' T', IsMovedGraph Γ H' T' ∧
      (∀ s, s.card = 2 →
        (s ∈ T'.faces ↔ (s ∈ T.faces ∧ s ≠ {x, y}) ∨ s = {x, c} ∨ s = {c, y})) ∧
      IsArcEdge a H' x c ∧ IsArcEdge a H' c y ∧
      ∀ p q, {p, q} ∈ T.faces → p ≠ q → ({p, q} : Finset (Fin 3 → ℝ)) ≠ {x, y} →
        IsArcEdge a H p q → IsArcEdge a H' p q := by
  classical
  have hxy : x ≠ y := fun e => hind.ne_zero 0 (by simp [e])
  have hcx : c ≠ x := fun e => hind.ne_zero 1 (by simp [e])
  rw [LinearIndependent.pair_iff] at hind
  have hcy : c ≠ y := fun e => by
    have := (hind 1 (-1) (by rw [e]; module)).1
    norm_num at this
  have hind' : LinearIndependent ℝ ![y - x, c - x] := LinearIndependent.pair_iff.2 hind
  have hbend : segment ℝ x c ∩ segment ℝ c y ⊆ {c} := by
    rintro z ⟨h1, h2⟩
    rw [segment_eq_image_lineMap] at h1 h2
    obtain ⟨s, hs, rfl⟩ := h1
    obtain ⟨t, ht, e⟩ := h2
    simp only [AffineMap.lineMap_apply_module] at e
    obtain ⟨e1, e2⟩ := hind t (1 - t - s) (by linear_combination (norm := module) e)
    rw [mem_singleton_iff, show s = 1 by linarith, AffineMap.lineMap_apply_one]
  have htri : ∀ {u v : Fin 3 → ℝ}, u ∈ ({x, y, c} : Set (Fin 3 → ℝ)) →
      v ∈ ({x, y, c} : Set (Fin 3 → ℝ)) → segment ℝ u v ⊆ convexHull ℝ {x, y, c} :=
    fun hu hv => segment_subset_convexHull hu hv
  obtain ⟨T', hT', hfaces⟩ := h.graph.exists_replaceEdge he hxy hcx hcy hbend
    fun s hs hs2 hne => by
      refine (inter_subset_inter_right _ ?_).trans (hmeet s hs hs2 hne)
      exact union_subset (htri (by simp) (by simp)) (htri (by simp) (by simp))
  -- the move
  let S := {s : Finset (Fin 3 → ℝ) // s ∈ T.faces ∧ s.card = 2 ∧ s ≠ {x, y}}
  have : Finite S := (h.graph.finite.subset fun s (hs : s ∈ T.faces ∧ _) => hs.1).to_subtype
  have hpq : ∀ s : S, ∃ p q, (s : Finset (Fin 3 → ℝ)) = {p, q} := fun s => by
    obtain ⟨p, q, -, e⟩ := Finset.card_eq_two.1 s.2.2.1
    exact ⟨p, q, e⟩
  choose p q hs using hpq
  obtain ⟨G, hG, hG', hout, hfix, hline⟩ := exists_triangleMove hind'
    (U := Metric.ball 0 1) Metric.isOpen_ball
    ((convex_ball _ _).convexHull_subset_iff.2 (by
      rintro z (rfl | rfl | rfl) <;> simpa using ‹_›)) p q fun s => by
      have := hmeet s.1 s.2.1 s.2.2.1 s.2.2.2
      rwa [hs s, Finset.coe_pair, convexHull_pair] at this
  have hcube := norm_le_and_norm_lt_of_fix G.injective fun z hz => hout z (by simpa using hz)
  set m : Fin 3 → ℝ := (1 / 2 : ℝ) • (x + y)
  have hm : AffineMap.lineMap x y (1 / 2 : ℝ) = m := by
    simp [m, AffineMap.lineMap_apply_module]; module
  have h1 : G '' segment ℝ x m = segment ℝ x c := by
    rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
    exact image_congr fun r hr => (hline r hr).1
  have h2 : G '' segment ℝ m y = segment ℝ c y := by
    rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
    exact image_congr fun r hr => (hline r hr).2
  have himg : G '' segment ℝ x y = segment ℝ x c ∪ segment ℝ c y := by
    rw [← segment_union_segment_lineMap (r := 1 / 2) ⟨by norm_num, by norm_num⟩ x y, hm,
      image_union, h1, h2]
  have hfix' : ∀ s ∈ T.faces, s.card = 2 → s ≠ {x, y} →
      ∀ z ∈ convexHull ℝ (s : Set (Fin 3 → ℝ)), G z = z := fun s hs' hs2 hne z hz => by
    refine hfix ⟨s, hs', hs2, hne⟩ z ?_
    rwa [← convexHull_pair, ← Finset.coe_pair, ← hs ⟨s, hs', hs2, hne⟩]
  have hGx : G x = x := by simpa using (hline 0 ⟨le_rfl, zero_le_one⟩).1
  have hGm : G m = c := by simpa using (hline 1 ⟨zero_le_one, le_rfl⟩).1
  have hGy : G y = y := by simpa using (hline 1 ⟨zero_le_one, le_rfl⟩).2
  obtain ⟨hd1, hd2⟩ := hm ▸ hd.split h.isPiecewiseAffineOn_symm hcont hinj
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨_, T', h.trans G hG hG' hcube hT'
    (space_eq_of_replace h.graph hT' he hcx.symm hcy hfaces hfix' himg), hfaces, ?_, ?_,
    fun u v huv hne hne' hd' => ?_⟩
  · simpa [hGx, hGm] using hd1.map G (by rw [hGx, hGm, h1])
  · simpa [hGy, hGm] using hd2.map G (by rw [hGy, hGm, h2])
  · have hfix'' : ∀ z ∈ segment ℝ u v, G z = z := fun z hz =>
      hfix' _ huv (Finset.card_pair hne) hne' z (by rwa [Finset.coe_pair, convexHull_pair])
    have hu := hfix'' u (left_mem_segment ℝ u v)
    have hv := hfix'' v (right_mem_segment ℝ u v)
    simpa [hu, hv] using hd'.map G (by
      rw [hu, hv]
      exact fun z hz => ⟨z, hz, hfix'' z hz⟩)

end HandleCalculus.Shadow
