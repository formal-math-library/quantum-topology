import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.StarBall
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles

/-!
# Slabs across the edges

In the body near the vertices and edges each edge has a slab, the points at which the weights of
its ends differ by at most an eighth and add up to at least three quarters: a disc, the cone over
the circle of the edge, times an interval. The open slabs leave one cell for each vertex, the
points at which it outweighs all others by an eighth, and the cells are balls, as they are star
shaped about the vertices and the links of the vertices are spheres.

## Main definitions

* `edgeSlab e`: the slab of an edge;
* `upperCell v`: the cell of a vertex;
* `upperSlab γ no i`: the parametrised slabs, from parameters of the circles.

## Main results

* `slabsInBody_upperSlab`: they are slabs in the upper body;
* `slabComplement_upperSlab`: their complement is made of the cells;
* `connectedComponentIn_slabComplement_upperSlab`: the cells are its components;
* `nonempty_upperCell_homeomorph`: the cells are closed balls.
-/

noncomputable section

open Set Metric Function

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex PLSmoothing

/-- The plane of the discs. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The unit disc times an interval. -/
private abbrev SlabBox : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {x : geometricRealization T.toAbstractSimplicialComplex} {e : T.Simplex 1}

/-- The slab of an edge: the weights of its ends differ by at most an eighth and add up to at
least three quarters. -/
def edgeSlab (e : T.Simplex 1) : Set (geometricRealization T.toAbstractSimplicialComplex) :=
  {x | |x.1 (e.1 0) - x.1 (e.1 1)| ≤ 1 / 8 ∧ 3 / 4 ≤ x.1 (e.1 0) + x.1 (e.1 1)}

/-- The cell of a vertex: the points of the upper body where its weight exceeds the others by an
eighth. -/
def upperCell (v : V) : Set (geometricRealization T.toAbstractSimplicialComplex) :=
  {x | x ∈ upperBody T ∧ ∀ w, w ≠ v → x.1 w + 1 / 8 ≤ x.1 v}

theorem edge_ends_ne (e : T.Simplex 1) : e.1 0 ≠ e.1 1 := fun h =>
  absurd (e.injective h) (by decide)

theorem edge_vertices_eq_pair (e : T.Simplex 1) : e.vertices = {e.1 0, e.1 1} := by
  ext w
  simp [Simplex.vertices, eq_comm]

theorem weight_add_add_le_one (x : geometricRealization T.toAbstractSimplicialComplex) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : x.1 u + x.1 v + x.1 w ≤ 1 := by
  have h : ∑ z ∈ ({u, v, w} : Finset V), x.1 z ≤ ∑ z, x.1 z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => nonneg_of_mem x.2 z
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton, sum_eq_one_of_mem x.2] at h
  linarith

theorem le_quarter_of_mem_edgeSlab (hx : x ∈ edgeSlab e) {w : V} (h0 : w ≠ e.1 0)
    (h1 : w ≠ e.1 1) : x.1 w ≤ 1 / 4 := by
  linarith [weight_add_add_le_one x (edge_ends_ne e) h0.symm h1.symm, hx.2]

theorem le_of_mem_edgeSlab (hx : x ∈ edgeSlab e) {w : V} (hw : w ∈ e.vertices) :
    5 / 16 ≤ x.1 w := by
  have h := abs_le.1 hx.1
  rw [edge_vertices_eq_pair] at hw
  rcases Finset.mem_insert.1 hw with rfl | hw
  · linarith [hx.2]
  · rw [Finset.mem_singleton.1 hw]
    linarith [hx.2]

theorem pairwise_disjoint_edgeSlab : Pairwise (Disjoint on edgeSlab (T := T)) := by
  intro e e' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ e'.vertices, w ∉ e.vertices := by
    by_contra! h
    exact hne (Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le h
      (by rw [Simplex.card_vertices, Simplex.card_vertices])).symm)
  rw [edge_vertices_eq_pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
  linarith [le_quarter_of_mem_edgeSlab hx hw'.1 hw'.2, le_of_mem_edgeSlab hx' hw]

theorem edgeSlab_subset_upperBody (e : T.Simplex 1) : edgeSlab e ⊆ upperBody T := fun x hx =>
  hx.2.trans (add_le_pairMax x.1 (edge_ends_ne e))

/-- Within a slab the middle level is met where the ends add up to three quarters. -/
theorem mem_surface_iff_of_mem_edgeSlab (hx : x ∈ edgeSlab e) :
    x ∈ lowerBody T ∩ upperBody T ↔ x.1 (e.1 0) + x.1 (e.1 1) = 3 / 4 := by
  refine ⟨fun h => le_antisymm ((add_le_pairMax x.1 (edge_ends_ne e)).trans h.1) hx.2,
    fun h => ⟨?_, edgeSlab_subset_upperBody e hx⟩⟩
  have hab := abs_le.1 hx.1
  have hle : ∀ w, x.1 w ≤ 7 / 16 := fun w => by
    by_cases h0 : w = e.1 0
    · subst h0
      linarith
    by_cases h1 : w = e.1 1
    · subst h1
      linarith
    linarith [le_quarter_of_mem_edgeSlab hx h0 h1]
  have : Nonempty V := ⟨e.1 0⟩
  show pairMax x.1 ≤ 3 / 4
  refine ciSup_le fun ⟨u, w⟩ => ?_
  split_ifs with huw
  · norm_num
  · by_cases hu : u = e.1 0 ∨ u = e.1 1
    · by_cases hw : w = e.1 0 ∨ w = e.1 1
      · rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact absurd rfl huw | linarith
      · rw [not_or] at hw
        linarith [hle u, le_quarter_of_mem_edgeSlab hx hw.1 hw.2]
    · rw [not_or] at hu
      linarith [hle w, le_quarter_of_mem_edgeSlab hx hu.1 hu.2]

theorem notMem_upperCell_of_mem_edgeSlab (hx : x ∈ edgeSlab e)
    (hlt : |x.1 (e.1 0) - x.1 (e.1 1)| < 1 / 8) (v : V) : x ∉ upperCell v := fun hv => by
  have h := abs_lt.1 hlt
  by_cases h0 : v = e.1 0
  · subst h0
    linarith [hv.2 (e.1 1) (edge_ends_ne e).symm]
  by_cases h1 : v = e.1 1
  · subst h1
    linarith [hv.2 (e.1 0) (edge_ends_ne e)]
  linarith [le_quarter_of_mem_edgeSlab hx h0 h1, hv.2 (e.1 0) (Ne.symm h0),
    le_of_mem_edgeSlab hx (Finset.mem_image_of_mem e.1 (Finset.mem_univ 0))]

theorem pairwise_disjoint_upperCell : Pairwise (Disjoint on upperCell (T := T)) := fun v w hvw =>
  Set.disjoint_left.2 fun x hv hw => by linarith [hv.2 w hvw.symm, hw.2 v hvw]

theorem isClosed_upperCell (v : V) : IsClosed (upperCell (T := T) v) := by
  have h : upperCell (T := T) v = upperBody T ∩ ⋂ w : {w // w ≠ v},
      {x | x.1 w.1 + 1 / 8 ≤ x.1 v} := by
    ext x
    simp [upperCell]
  rw [h]
  exact isClosed_upperBody.inter (isClosed_iInter fun w => isClosed_le
    (((continuous_apply w.1).comp continuous_subtype_val).add continuous_const)
    ((continuous_apply v).comp continuous_subtype_val))

/-- Off the open slabs the upper body consists of the cells. -/
theorem exists_upperCell_or_edgeSlab (hx : x ∈ upperBody T) :
    (∃ v, x ∈ upperCell v) ∨
      ∃ e : T.Simplex 1, x ∈ edgeSlab e ∧ |x.1 (e.1 0) - x.1 (e.1 1)| < 1 / 8 := by
  have hpm : (3 / 4 : ℝ) ≤ pairMax x.1 := hx
  rcases isEmpty_or_nonempty (V × V) with hV | hV
  · rw [pairMax, Real.iSup_of_isEmpty] at hpm
    norm_num at hpm
  obtain ⟨⟨p, q⟩, hpq⟩ := exists_eq_ciSup_of_finite
    (f := fun r : V × V => if r.1 = r.2 then (0 : ℝ) else x.1 r.1 + x.1 r.2)
  simp only at hpq
  rw [show pairMax x.1 = _ from hpq.symm] at hpm
  by_cases hne : p = q
  · rw [if_pos hne] at hpm
    norm_num at hpm
  rw [if_neg hne] at hpm
  obtain ⟨u, w, huw, hmax, hle, hwu⟩ : ∃ u w : V, u ≠ w ∧ pairMax x.1 = x.1 u + x.1 w ∧
      3 / 4 ≤ x.1 u + x.1 w ∧ x.1 w ≤ x.1 u := by
    have h : pairMax x.1 = x.1 p + x.1 q := (hpq.symm.trans (if_neg hne) :)
    rcases le_total (x.1 q) (x.1 p) with h' | h'
    · exact ⟨p, q, hne, h, hpm, h'⟩
    · exact ⟨q, p, Ne.symm hne, h.trans (add_comm _ _), hpm.trans (add_comm _ _).le, h'⟩
  by_cases hd : x.1 w + 1 / 8 ≤ x.1 u
  · refine .inl ⟨u, hx, fun z hz => ?_⟩
    rcases eq_or_ne z w with rfl | hzw
    · exact hd
    · linarith [add_le_pairMax x.1 hz.symm]
  · refine .inr ?_
    have h0u := nonneg_of_mem x.2 u
    have hsub : ({u, w} : Finset V) ⊆ positiveSupport x.1 := fun z hz => by
      rw [mem_positiveSupport]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · linarith
      · rw [Finset.mem_singleton.1 hz]
        linarith
    obtain ⟨e, he⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 1)
      ((T.toAbstractSimplicialComplex.isRelLowerSet_faces (positiveSupport_mem_faces x.2)).2 hsub
        (Finset.insert_nonempty _ _)) (Finset.card_pair huw)
    rw [edge_vertices_eq_pair] at he
    have habs : |x.1 u - x.1 w| < 1 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h0 := he ▸ Finset.mem_insert_self (e.1 0) {e.1 1}
    have h1 := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (e.1 1))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
    refine ⟨e, ?_⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) (edge_ends_ne e)
    · rw [edgeSlab, Set.mem_ofPred_eq, h0, h1]
      exact ⟨⟨habs.le, hle⟩, habs⟩
    · rw [edgeSlab, Set.mem_ofPred_eq, h0, h1, abs_sub_comm]
      exact ⟨⟨habs.le, hle.trans (add_comm _ _).le⟩, habs⟩
    · exact absurd (h0.trans h1.symm) (edge_ends_ne e)

section Param

variable (e) (γ : sphere (0 : E2) 1 ≃ₜ upperCircle e)

/-- The cone from the origin over the circle of an edge. -/
def edgeCone (z : E2) : V → ℝ :=
  if hz : z = 0 then 0
  else ‖z‖ • (γ ⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩).1.1

/-- The point of the slab of an edge with given parameters. -/
def edgeSlabWeights (w : SlabBox) : V → ℝ := fun u =>
  edgeCone e γ w.1 u + (1 - ‖(w.1 : E2)‖) / 2 * ((if u = e.1 0 then 1 else 0) +
    if u = e.1 1 then 1 else 0) +
    (w.2 : ℝ) / 16 * ((if u = e.1 0 then 1 else 0) - if u = e.1 1 then 1 else 0)

theorem edgeCone_of_ne {z : E2} (hz : z ≠ 0) :
    ∃ c : upperCircle e, edgeCone e γ z = ‖z‖ • c.1.1 :=
  ⟨_, dif_neg hz⟩

theorem edgeCone_ends (z : E2) :
    edgeCone e γ z (e.1 0) = ‖z‖ * (3 / 8) ∧ edgeCone e γ z (e.1 1) = ‖z‖ * (3 / 8) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [edgeCone]
  · obtain ⟨c, hc⟩ := edgeCone_of_ne e γ hz
    simp [hc, c.2.1, c.2.2]

theorem continuous_edgeCone : Continuous (edgeCone e γ) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, show edgeCone e γ 0 = 0 from dif_pos rfl]
    refine squeeze_zero_norm (fun w => ?_) (continuous_norm.tendsto' _ _ norm_zero)
    rcases eq_or_ne w 0 with rfl | hw
    · simp [edgeCone]
    · obtain ⟨c, hc⟩ := edgeCone_of_ne e γ hw
      rw [hc, norm_smul, norm_norm]
      refine mul_le_of_le_one_right (norm_nonneg w) ((pi_norm_le_iff_of_nonneg zero_le_one).2
        fun u => ?_)
      rw [Real.norm_of_nonneg (nonneg_of_mem c.1.2.1 u), ← sum_eq_one_of_mem c.1.2.1]
      exact Finset.single_le_sum (fun v _ => nonneg_of_mem c.1.2.1 v) (Finset.mem_univ u)
  · have h : ContinuousOn (edgeCone e γ) {0}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let d : ({0}ᶜ : Set E2) → sphere (0 : E2) 1 := fun w => ⟨‖(w : E2)‖⁻¹ • (w : E2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)]⟩
      have hd : Continuous d := ((continuous_subtype_val.norm.inv₀ fun w =>
        norm_ne_zero_iff.2 w.2).smul continuous_subtype_val).subtype_mk _
      exact (continuous_subtype_val.norm.smul (continuous_subtype_val.comp
        (continuous_subtype_val.comp (γ.continuous.comp hd)))).congr fun w => by
          simp only [Set.domRestrict, edgeCone]
          rw [dif_neg (show (w : E2) ≠ 0 from w.2)]
          rfl
    exact h.continuousAt (isOpen_compl_singleton.mem_nhds hz)

theorem continuous_edgeSlabWeights : Continuous (edgeSlabWeights e γ) := by
  have := continuous_edgeCone e γ
  unfold edgeSlabWeights
  fun_prop

theorem edgeSlabWeights_zero (w : SlabBox) :
    edgeSlabWeights e γ w (e.1 0) = 1 / 2 - ‖(w.1 : E2)‖ / 8 + (w.2 : ℝ) / 16 := by
  simp only [edgeSlabWeights, (edgeCone_ends e γ _).1, if_neg (edge_ends_ne e), if_pos]
  ring

theorem edgeSlabWeights_one (w : SlabBox) :
    edgeSlabWeights e γ w (e.1 1) = 1 / 2 - ‖(w.1 : E2)‖ / 8 - (w.2 : ℝ) / 16 := by
  simp only [edgeSlabWeights, (edgeCone_ends e γ _).2, if_neg (edge_ends_ne e).symm, if_pos]
  ring

theorem edgeSlabWeights_of_ne (w : SlabBox) {u : V} (h0 : u ≠ e.1 0) (h1 : u ≠ e.1 1) :
    edgeSlabWeights e γ w u = edgeCone e γ w.1 u := by
  simp [edgeSlabWeights, h0, h1]

theorem sum_edgeSlabWeights (w : SlabBox) : ∑ u, edgeSlabWeights e γ w u = 1 := by
  have hc : ∑ u, edgeCone e γ w.1 u = ‖(w.1 : E2)‖ := by
    rcases eq_or_ne (w.1 : E2) 0 with hz | hz
    · simp [edgeCone, hz]
    · obtain ⟨c, hc⟩ := edgeCone_of_ne e γ hz
      simp [hc, ← Finset.mul_sum, sum_eq_one_of_mem c.1.2.1]
  simp only [edgeSlabWeights, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hc]
  ring

theorem edgeSlabWeights_mem (w : SlabBox) :
    edgeSlabWeights e γ w ∈ geometricRealization T.toAbstractSimplicialComplex := by
  have hr : ‖(w.1 : E2)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.1.2
  obtain ⟨s, hs, he, hsupp⟩ : ∃ s ∈ T.faces, e.1 0 ∈ s ∧ e.1 1 ∈ s ∧
      ∀ u ∉ s, edgeCone e γ w.1 u = 0 := by
    rcases eq_or_ne (w.1 : E2) 0 with hz | hz
    · exact ⟨e.vertices, e.2.2, Finset.mem_image_of_mem e.1 (Finset.mem_univ _),
        Finset.mem_image_of_mem e.1 (Finset.mem_univ _), fun u _ => by simp [edgeCone, hz]⟩
    · obtain ⟨c, hc⟩ := edgeCone_of_ne e γ hz
      exact ⟨positiveSupport c.1.1, positiveSupport_mem_faces c.1.2.1,
        mem_positiveSupport.2 (by rw [c.2.1]; norm_num),
        mem_positiveSupport.2 (by rw [c.2.2]; norm_num), fun u hu => by
          simp [hc, eq_zero_of_notMem_positiveSupport c.1.2.1 hu]⟩
  refine mem_geometricRealization hs (fun u => ?_) (sum_edgeSlabWeights e γ w) fun u hu => ?_
  · by_cases h0 : u = e.1 0
    · subst h0
      rw [edgeSlabWeights_zero]
      linarith [w.2.2.1]
    by_cases h1 : u = e.1 1
    · subst h1
      rw [edgeSlabWeights_one]
      linarith [w.2.2.2]
    rw [edgeSlabWeights_of_ne e γ w h0 h1]
    rcases eq_or_ne (w.1 : E2) 0 with hz | hz
    · simp [edgeCone, hz]
    · obtain ⟨c, hc⟩ := edgeCone_of_ne e γ hz
      rw [hc]
      exact mul_nonneg (norm_nonneg _) (nonneg_of_mem c.1.2.1 u)
  · rw [edgeSlabWeights_of_ne e γ w (by rintro rfl; exact hu he)
      (by rintro rfl; exact hu hsupp.1)]
    exact hsupp.2 u hu

/-- The slab of an edge, parametrised. -/
def edgeSlabMap (w : SlabBox) : geometricRealization T.toAbstractSimplicialComplex :=
  ⟨edgeSlabWeights e γ w, edgeSlabWeights_mem e γ w⟩

theorem continuous_edgeSlabMap : Continuous (edgeSlabMap e γ) :=
  (continuous_edgeSlabWeights e γ).subtype_mk _

theorem edgeSlabMap_sub (w : SlabBox) :
    (edgeSlabMap e γ w).1 (e.1 0) - (edgeSlabMap e γ w).1 (e.1 1) = (w.2 : ℝ) / 8 := by
  simp only [edgeSlabMap, edgeSlabWeights_zero, edgeSlabWeights_one]
  ring

theorem edgeSlabMap_add (w : SlabBox) :
    (edgeSlabMap e γ w).1 (e.1 0) + (edgeSlabMap e γ w).1 (e.1 1) = 1 - ‖(w.1 : E2)‖ / 4 := by
  simp only [edgeSlabMap, edgeSlabWeights_zero, edgeSlabWeights_one]
  ring

theorem range_edgeSlabMap : range (edgeSlabMap e γ) = edgeSlab e := by
  refine Subset.antisymm (range_subset_iff.2 fun w => ⟨?_, ?_⟩) fun x hx => ?_
  · rw [edgeSlabMap_sub, abs_le]
    exact ⟨by linarith [w.2.2.1], by linarith [w.2.2.2]⟩
  · rw [edgeSlabMap_add]
    linarith [mem_closedBall_zero_iff.1 w.1.2]
  obtain ⟨hd, hs⟩ := hx
  have hd' := abs_le.1 hd
  set a := x.1 (e.1 0)
  set b := x.1 (e.1 1)
  have hle : a + b ≤ 1 := by
    have h : ∑ z ∈ ({e.1 0, e.1 1} : Finset V), x.1 z ≤ ∑ z, x.1 z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => nonneg_of_mem x.2 z
    rwa [Finset.sum_pair (edge_ends_ne e), sum_eq_one_of_mem x.2] at h
  set t : Icc (-1 : ℝ) 1 := ⟨8 * (a - b), by linarith, by linarith⟩
  rcases hle.eq_or_lt with hone | hlt
  · refine ⟨(⟨0, mem_closedBall_self zero_le_one⟩, t), Subtype.ext (funext fun u => ?_)⟩
    by_cases h0 : u = e.1 0
    · subst h0
      simp only [edgeSlabMap, edgeSlabWeights_zero, norm_zero, t]
      linarith
    by_cases h1 : u = e.1 1
    · subst h1
      simp only [edgeSlabMap, edgeSlabWeights_one, norm_zero, t]
      linarith
    show edgeSlabWeights e γ _ u = x.1 u
    rw [edgeSlabWeights_of_ne e γ _ h0 h1, edgeCone, dif_pos rfl, Pi.zero_apply]
    exact le_antisymm (nonneg_of_mem x.2 u)
      (by linarith [weight_add_add_le_one x (edge_ends_ne e) (Ne.symm h0) (Ne.symm h1)])
  set r := 4 * (1 - (a + b))
  have hr : 0 < r := by linarith
  let c : V → ℝ := fun u =>
    if u = e.1 0 then 3 / 8 else if u = e.1 1 then 3 / 8 else x.1 u / r
  have hca : c (e.1 0) = 3 / 8 := if_pos rfl
  have hcb : c (e.1 1) = 3 / 8 := (if_neg (edge_ends_ne e).symm).trans (if_pos rfl)
  have hc : c ∈ geometricRealization T.toAbstractSimplicialComplex := by
    refine mem_geometricRealization (positiveSupport_mem_faces x.2) (fun u => ?_) ?_ fun u hu => ?_
    · simp only [c]
      split_ifs
      exacts [by norm_num, by norm_num, div_nonneg (nonneg_of_mem x.2 u) hr.le]
    · have hsplit : ∀ f : V → ℝ, ∑ u, f u = f (e.1 0) + f (e.1 1) +
          ∑ u ∈ (Finset.univ.erase (e.1 0)).erase (e.1 1), f u := fun f => by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (e.1 0)),
          ← Finset.add_sum_erase _ f
            (Finset.mem_erase.2 ⟨(edge_ends_ne e).symm, Finset.mem_univ _⟩)]
        ring
      have hx' := hsplit x.1
      rw [sum_eq_one_of_mem x.2] at hx'
      rw [hsplit c, Finset.sum_congr rfl fun u hu => show c u = x.1 u / r by
        simp only [Finset.mem_erase] at hu
        simp [c, hu.1, hu.2.1], ← Finset.sum_div, hca, hcb,
        show ∑ u ∈ (Finset.univ.erase (e.1 0)).erase (e.1 1), x.1 u = r / 4 by
          simp only [r]; linarith]
      field_simp
      ring
    · have h0 : ∀ {w}, w ∈ e.vertices → 5 / 16 ≤ x.1 w := le_of_mem_edgeSlab ⟨hd, hs⟩
      have hne : ∀ w ∈ e.vertices, u ≠ w := fun w hw h =>
        hu (h ▸ mem_positiveSupport.2 (by linarith [h0 hw]))
      simp [c, hne _ (Finset.mem_image_of_mem e.1 (Finset.mem_univ 0)),
        hne _ (Finset.mem_image_of_mem e.1 (Finset.mem_univ 1)),
        eq_zero_of_notMem_positiveSupport x.2 hu]
  have hslab : (⟨c, hc⟩ : geometricRealization T.toAbstractSimplicialComplex) ∈ edgeSlab e := by
    simp only [edgeSlab, Set.mem_ofPred_eq, hca, hcb]
    norm_num
  have hsurf := (mem_surface_iff_of_mem_edgeSlab hslab).2 (by
    show c (e.1 0) + c (e.1 1) = 3 / 4
    rw [hca, hcb]
    norm_num)
  set u₀ := γ.symm ⟨⟨c, hc, le_antisymm hsurf.1 hsurf.2⟩, hca, hcb⟩
  have hn : ‖r • (u₀ : E2)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 u₀.2, mul_one]
  have hne : r • (u₀ : E2) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact hr.ne')
  refine ⟨(⟨r • (u₀ : E2), mem_closedBall_zero_iff.2 (by rw [hn]; simp only [r]; linarith)⟩, t),
    Subtype.ext (funext fun u => ?_)⟩
  by_cases h0 : u = e.1 0
  · subst h0
    simp only [edgeSlabMap, edgeSlabWeights_zero, hn, t, r]
    linarith
  by_cases h1 : u = e.1 1
  · subst h1
    simp only [edgeSlabMap, edgeSlabWeights_one, hn, t, r]
    linarith
  have hu₀ : (⟨‖r • (u₀ : E2)‖⁻¹ • r • (u₀ : E2), by
      rw [hn, inv_smul_smul₀ hr.ne']; exact u₀.2⟩ : sphere (0 : E2) 1) = u₀ :=
    Subtype.ext (by simp only [hn, inv_smul_smul₀ hr.ne'])
  show edgeSlabWeights e γ _ u = x.1 u
  rw [edgeSlabWeights_of_ne e γ _ h0 h1, edgeCone, dif_neg hne, hu₀, γ.apply_symm_apply, hn,
    Pi.smul_apply, smul_eq_mul]
  simp only [c, if_neg h0, if_neg h1]
  field_simp

theorem edgeSlabMap_injective : Injective (edgeSlabMap e γ) := by
  rintro ⟨z, s⟩ ⟨z', s'⟩ h
  obtain rfl : s = s' := Subtype.ext (by
    have := edgeSlabMap_sub e γ (z, s)
    rw [h, edgeSlabMap_sub] at this
    linarith)
  have hn : ‖(z : E2)‖ = ‖(z' : E2)‖ := by
    have := edgeSlabMap_add e γ (z, s)
    rw [h, edgeSlabMap_add] at this
    linarith
  refine Prod.ext (Subtype.ext ?_) rfl
  rcases eq_or_ne (z : E2) 0 with hz | hz
  · rw [hz, eq_comm, ← norm_eq_zero, ← hn, hz, norm_zero]
  have hz' : (z' : E2) ≠ 0 := by rwa [← norm_ne_zero_iff, ← hn, norm_ne_zero_iff]
  have hcone : edgeCone e γ z = edgeCone e γ z' := funext fun u => by
    have hu := congrFun (congrArg Subtype.val h) u
    simp only [edgeSlabMap, edgeSlabWeights, hn] at hu
    linarith
  simp only [edgeCone, dif_neg hz, dif_neg hz', hn] at hcone
  have hγ := congrArg Subtype.val (γ.injective (Subtype.ext (Subtype.ext
    (smul_right_injective (V → ℝ) (norm_ne_zero_iff.2 hz') hcone))))
  exact smul_right_injective E2 (inv_ne_zero (norm_ne_zero_iff.2 hz')) (by simpa [hn] using hγ)

theorem isEmbedding_edgeSlabMap : Topology.IsEmbedding (edgeSlabMap e γ) :=
  ((continuous_edgeSlabMap e γ).isClosedEmbedding (edgeSlabMap_injective e γ)).isEmbedding

theorem edgeSlabMap_mem_surface_iff (w : SlabBox) :
    edgeSlabMap e γ w ∈ lowerBody T ∩ upperBody T ↔ ‖(w.1 : E2)‖ = 1 := by
  rw [mem_surface_iff_of_mem_edgeSlab (range_edgeSlabMap e γ ▸ mem_range_self w), edgeSlabMap_add]
  constructor <;> intro h <;> linarith

theorem image_edgeSlabMap_middle :
    edgeSlabMap e γ '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun x : Surface T => collar T (x, 0)) '' upperCircle e := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    obtain ⟨c, hc⟩ := edgeCone_of_ne e γ (z := (w.1 : E2))
      (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero))
    refine ⟨c.1, c.2, Subtype.ext (funext fun u => ?_)⟩
    simp [collar_zero, edgeSlabMap, edgeSlabWeights, hc, hw, hw']
  · rintro ⟨c, hc, rfl⟩
    set u₀ := γ.symm ⟨c, hc⟩
    have hn : ‖(u₀ : E2)‖ = 1 := mem_sphere_zero_iff_norm.1 u₀.2
    refine ⟨(⟨u₀, sphere_subset_closedBall u₀.2⟩, ⟨0, by norm_num⟩), ⟨hn, rfl⟩,
      Subtype.ext (funext fun u => ?_)⟩
    have hne : (u₀ : E2) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    simp [collar_zero, edgeSlabMap, edgeSlabWeights, edgeCone, hn, hne, u₀]

theorem edgeSlabMap_faceLevel_mem_upperCell (z : closedBall (0 : E2) 1) (b : Bool) :
    edgeSlabMap e γ (z, faceLevel b) ∈ upperCell (e.1 (if b then 0 else 1)) := by
  have hm : edgeSlabMap e γ (z, faceLevel b) ∈ edgeSlab e :=
    range_edgeSlabMap e γ ▸ mem_range_self _
  refine ⟨edgeSlab_subset_upperBody e hm, fun w hw => ?_⟩
  have hd := edgeSlabMap_sub e γ (z, faceLevel b)
  have hs := edgeSlabMap_add e γ (z, faceLevel b)
  have hr : ‖(z : E2)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  cases b <;> simp only [faceLevel, Bool.false_eq_true, if_false, if_true] at hw hd hs hm ⊢
  · by_cases h0 : w = e.1 0
    · subst h0
      linarith
    · linarith [le_quarter_of_mem_edgeSlab hm h0 hw]
  · by_cases h1 : w = e.1 1
    · subst h1
      linarith
    · linarith [le_quarter_of_mem_edgeSlab hm hw h1]

end Param

variable {m : ℕ} (γ : ∀ e : T.Simplex 1, sphere (0 : E2) 1 ≃ₜ upperCircle e)
  (no : Fin m ≃ T.Simplex 1)

/-- The slabs of the edges, numbered by `no`. -/
def upperSlab (i : Fin m) : SlabBox → geometricRealization T.toAbstractSimplicialComplex :=
  edgeSlabMap (no i) (γ (no i))

/-- The slabs of the edges are slabs in the upper body. -/
theorem slabsInBody_upperSlab (hU : IsTopologicalManifoldWithBoundary 3 (upperBody T))
    (hbd : Subtype.val '' manifoldBoundary 3 (upperBody T) = lowerBody T ∩ upperBody T) :
    SlabsInBody (upperSlab γ no) (upperBody T) (lowerBody T ∩ upperBody T) where
  isManifold := hU
  isCompact :=
    have := isCompact_iff_compactSpace.1
      (Stellar.isCompact_geometricRealization T.toAbstractSimplicialComplex)
    isClosed_upperBody.isCompact
  boundary_eq := hbd
  isEmbedding i := isEmbedding_edgeSlabMap (no i) (γ (no i))
  range_subset i := (range_edgeSlabMap (no i) (γ (no i))).trans_subset (edgeSlab_subset_upperBody _)
  mem_iff i w := edgeSlabMap_mem_surface_iff (no i) (γ (no i)) w
  disjoint i j hij := by
    simp only [upperSlab, range_edgeSlabMap]
    exact pairwise_disjoint_edgeSlab fun h => hij (no.injective h)

/-- The middles of the rims are the circles of the edges. -/
theorem image_upperSlab_middle (i : Fin m) :
    upperSlab γ no i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun x : Surface T => collar T (x, 0)) '' upperCircle (no i) :=
  image_edgeSlabMap_middle (no i) (γ (no i))

/-- The faces of a slab lie in the cells of the ends of its edge. -/
theorem range_slabFace_upperSlab_subset (i : Fin m) (b : Bool) :
    range (slabFace (upperSlab γ no) (i, b)) ⊆ upperCell ((no i).1 (if b then 0 else 1)) :=
  range_subset_iff.2 fun z => edgeSlabMap_faceLevel_mem_upperCell (no i) (γ (no i)) z b

/-- Off the open slabs the upper body is the union of the cells. -/
theorem slabComplement_upperSlab :
    slabComplement (upperSlab γ no) (upperBody T) = ⋃ v, upperCell v := by
  ext x
  simp only [slabComplement, Set.mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨hx, hnot⟩
    rcases exists_upperCell_or_edgeSlab hx with h | ⟨e, he, hlt⟩
    · exact h
    obtain ⟨i, rfl⟩ := no.surjective e
    rw [← range_edgeSlabMap (no i) (γ (no i))] at he
    obtain ⟨w, rfl⟩ := he
    refine absurd ⟨w, ?_, rfl⟩ (hnot i)
    rw [edgeSlabMap_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hlt
    show |(w.2 : ℝ)| < 1
    linarith
  · rintro ⟨v, hv⟩
    refine ⟨hv.1, ?_⟩
    rintro i ⟨w, hw, rfl⟩
    refine notMem_upperCell_of_mem_edgeSlab (e := no i)
      (range_edgeSlabMap (no i) (γ (no i)) ▸ mem_range_self w) ?_ v hv
    rw [upperSlab, edgeSlabMap_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact div_lt_div_of_pos_right hw (by norm_num)

/-- A preconnected cell is the component of each of its points. -/
theorem connectedComponentIn_slabComplement_upperSlab {v : V}
    (hv : IsPreconnected (upperCell (T := T) v))
    {x : geometricRealization T.toAbstractSimplicialComplex} (hx : x ∈ upperCell v) :
    connectedComponentIn (slabComplement (upperSlab γ no) (upperBody T)) x = upperCell v := by
  rw [slabComplement_upperSlab]
  have hsub : upperCell v ⊆ ⋃ u, upperCell (T := T) u := fun y hy => mem_iUnion.2 ⟨v, hy⟩
  refine subset_antisymm ?_ (hv.subset_connectedComponentIn hx hsub)
  have hclosed : IsClosed (⋃ u ∈ {u : V | u ≠ v}, upperCell (T := T) u) :=
    (Set.toFinite _).isClosed_biUnion fun u _ => isClosed_upperCell u
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (isClosed_upperCell v) hclosed (fun y hy => ?_)
    (eq_empty_of_forall_notMem fun y hy => ?_)).resolve_right fun h => ?_
  · obtain ⟨u, hu⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    rcases eq_or_ne u v with rfl | hne
    exacts [.inl hu, .inr (mem_biUnion hne hu)]
  · obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy.2.2
    exact Set.disjoint_left.1 (pairwise_disjoint_upperCell hu) hyu hy.2.1
  · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn (hsub hx)))
    exact Set.disjoint_left.1 (pairwise_disjoint_upperCell hu) hxu hx

section Ball

variable {n : ℕ} {S : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]

/-- The cell of a vertex of a triangulated three-manifold without boundary is a closed ball. -/
theorem nonempty_upperCell_homeomorph (f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅) (v : Fin n) :
    Nonempty (upperCell (T := S) v ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let T' : Triangulation M := ⟨n, S.toAbstractSimplicialComplex, f⟩
  obtain ⟨θ, hθc, hθ⟩ := T'.exists_bijOn_sphere hM hb v
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v, Finset.mem_univ _⟩
  let top : (Fin n → ℝ) → ℝ := fun y => Finset.univ.sup' hne y
  let D : (Fin n → ℝ) → ℝ := fun y => max (8 / 7 * (1 + top y)) (4 * (1 - top y))
  have htop : ∀ y ∈ vertexLink S.toAbstractSimplicialComplex v,
      ∃ w, w ≠ v ∧ top y = y w ∧ ∀ u, y u ≤ y w := fun y hy => by
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' hne y
    have hle : ∀ u, y u ≤ y w := fun u => hw ▸ Finset.le_sup' y (Finset.mem_univ u)
    refine ⟨w, ?_, hw, hle⟩
    rintro rfl
    have : ∑ u, y u ≤ 0 := Finset.sum_nonpos fun u _ => (hle u).trans hy.2.1.le
    rw [sum_eq_one_of_mem hy.1] at this
    linarith
  have hD : Continuous D := by
    have : Continuous top := Continuous.finset_sup'_apply hne fun u _ => continuous_apply u
    fun_prop
  obtain ⟨d, hd, -, himage⟩ := T'.exists_starBall hθc hθ (D := D) hD.continuousOn fun y hy => by
    obtain ⟨w, -, hw, -⟩ := htop y hy
    exact lt_max_of_lt_left (by rw [hw]; linarith [nonneg_of_mem hy.1 w])
  have hex : ∃ w, w ≠ v := by
    obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).2
      zero_le_one
    obtain ⟨y, hy, -⟩ := hθ.surjOn hp
    exact (htop y hy).imp fun _ h => h.1
  have hcell : upperCell (T := S) v =
      {x | 0 < x.1 v ∧ (1 - x.1 v) * D (linkPoint v x.1) ≤ 1} := by
    ext x
    have hsum : ∀ u, u ≠ v → x.1 v + x.1 u ≤ 1 := fun u hu => by
      have h : ∑ z ∈ ({v, u} : Finset (Fin n)), x.1 z ≤ ∑ z, x.1 z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun z _ _ => nonneg_of_mem x.2 z
      rwa [Finset.sum_pair hu.symm, sum_eq_one_of_mem x.2] at h
    obtain ⟨w₀, hw₀⟩ := hex
    have hv1 : x.1 v ≤ 1 := by linarith [hsum w₀ hw₀, nonneg_of_mem x.2 w₀]
    by_cases hone : x.1 v = 1
    · refine iff_of_true ⟨le_trans ?_ (add_le_pairMax x.1 hw₀.symm), fun w hw => ?_⟩
        ⟨by rw [hone]; exact one_pos, by simp [hone]⟩
      · linarith [nonneg_of_mem x.2 w₀]
      · linarith [hsum w hw]
    have hlt : 0 < 1 - x.1 v := sub_pos.2 (lt_of_le_of_ne hv1 hone)
    have hlink : ∀ u, u ≠ v → x.1 u = (1 - x.1 v) * linkPoint v x.1 u := fun u hu => by
      rw [linkPoint, if_neg hu, mul_div_cancel₀ _ hlt.ne']
    constructor
    · intro hx
      have hpos : 0 < x.1 v := by linarith [hx.2 w₀ hw₀, nonneg_of_mem x.2 w₀]
      obtain ⟨w, hwv, hw, hle⟩ := htop _ (linkPoint_mem x.2 hpos (by linarith))
      refine ⟨hpos, ?_⟩
      simp only [D, mul_max_of_nonneg _ _ hlt.le, hw, max_le_iff]
      have hxw := hlink w hwv
      refine ⟨by nlinarith [hx.2 w hwv], ?_⟩
      have hmax : x.1 v + x.1 w ≥ 3 / 4 := by
        refine le_trans (show (3 : ℝ) / 4 ≤ pairMax x.1 from hx.1) ?_
        have : Nonempty (Fin n) := ⟨v⟩
        refine ciSup_le fun ⟨p, q⟩ => ?_
        have hnn := nonneg_of_mem x.2 w
        have hle' : ∀ u, u ≠ v → x.1 u ≤ x.1 w := fun u hu => by
          rw [hlink u hu, hxw]
          exact mul_le_mul_of_nonneg_left (hle u) hlt.le
        have hbig : ∀ u, x.1 u ≤ x.1 v := fun u => by
          rcases eq_or_ne u v with rfl | hu
          exacts [le_rfl, by linarith [hx.2 u hu]]
        split_ifs with hpq
        · linarith
        · rcases eq_or_ne q v with rfl | hq
          · linarith [hle' p hpq]
          · linarith [hbig p, hle' q hq]
      nlinarith
    · rintro ⟨hpos, hle1⟩
      obtain ⟨w, hwv, hw, hle⟩ := htop _ (linkPoint_mem x.2 hpos (by linarith))
      simp only [D, mul_max_of_nonneg _ _ hlt.le, hw, max_le_iff] at hle1
      have hxw := hlink w hwv
      refine ⟨le_trans ?_ (add_le_pairMax x.1 hwv.symm), fun u hu => ?_⟩
      · nlinarith [hle1.2]
      · have := mul_le_mul_of_nonneg_left (hle u) hlt.le
        rw [← hlink u hu, ← hxw] at this
        nlinarith [hle1.1]
  exact ⟨((Homeomorph.setCongr (hcell.trans himage.symm)).trans
    (hd.isEmbedding.homeomorphImage (closedBall 0 1)).symm)⟩

/-- The cells of a triangulated three-manifold are connected. -/
theorem isPreconnected_upperCell (f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅) (v : Fin n) :
    IsPreconnected (upperCell (T := S) v) := by
  obtain ⟨ψ⟩ := nonempty_upperCell_homeomorph f hM hb v
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have h := isPreconnected_range (continuous_subtype_val.comp ψ.symm.continuous)
  rwa [range_comp, ψ.symm.surjective.range_eq, image_univ, Subtype.range_coe] at h

/-- The components off the slabs of a triangulated three-manifold are closed balls. -/
theorem nonempty_component_homeomorph (f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)
    (γ : ∀ e : S.Simplex 1, sphere (0 : E2) 1 ≃ₜ upperCircle e) (no : Fin m ≃ S.Simplex 1) :
    ∀ z ∈ slabComplement (upperSlab γ no) (upperBody S),
      Nonempty (connectedComponentIn (slabComplement (upperSlab γ no) (upperBody S)) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro z hz
  obtain ⟨v, hv⟩ := mem_iUnion.1 (slabComplement_upperSlab γ no ▸ hz)
  obtain ⟨ψ⟩ := nonempty_upperCell_homeomorph f hM hb v
  rw [connectedComponentIn_slabComplement_upperSlab γ no (isPreconnected_upperCell f hM hb v) hv]
  exact ⟨ψ⟩

end Ball

end Canon.Kuperberg.TriangulationDiagram

end
