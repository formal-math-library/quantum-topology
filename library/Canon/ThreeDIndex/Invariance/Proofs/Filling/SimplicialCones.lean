/-
Simplicial cones with interior and the simplices around a point of a cell.
-/
import Canon.Lemmas.SpineCalculus.Filling.GenericPoints
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Layout
import Mathlib.Analysis.Convex.Topology

/-!
# Simplices around a point

The cone over a basis is closed with the points of positive coordinates inside. So the simplices
of a triangulated cell that contain a given point are connected through common triangles that
contain its weights.

## Main results

* `SpineCalculus.Filling.isClosed_inCone`, `nonempty_interior_inCone`: simplicial cones.
* `SpineCalculus.Filling.IsLayout.conn_solid`: the simplices around a point are connected.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells
open Finsupp (linearCombination)
open scoped Topology

namespace SpineCalculus.Filling

variable {ι : Type*} {w : ι → Space} {s : Finset ι}

/-- The cone over a basis: non-negative coordinates. -/
theorem inCone_iff_repr (hs : LinearIndepOn ℝ w (s : Set ι))
    (htop : Submodule.span ℝ (w '' s) = ⊤) :
    ∃ b : Module.Basis (s : Set ι) ℝ Space, (∀ a, b a = w a) ∧
      ∀ y, InCone w s y ↔ ∀ a, 0 ≤ b.coord a y := by
  classical
  let b := Module.Basis.mk (v := fun a : (s : Set ι) => w a) hs.linearIndependent
    (by rw [← Set.image_eq_range, htop])
  have hb : ∀ a, b a = w a := fun a => by simp [b, Module.Basis.mk_apply]
  refine ⟨b, hb, fun y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩ a
    have e : linearCombination ℝ w c = ∑ x : (s : Set ι), c x • b x := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset c hc.support_subset
        (fun i r => r • w i) fun i _ => zero_smul ℝ (w i), ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun x _ => by rw [hb]
    rw [e, Module.Basis.coord_apply, b.repr_sum_self]
    exact hc.nonneg _
  · refine ⟨∑ x : (s : Set ι), Finsupp.single (x : ι) (b.coord x y), ?_, ?_⟩
    · exact Finset.sum_induction _ (IsWeights s) (fun _ _ => IsWeights.add)
        ⟨fun _ => le_rfl, by simp⟩ fun x _ => isWeights_single (Finset.mem_coe.1 x.2) (h x)
    · simp only [map_sum, Finsupp.linearCombination_single, ← hb]
      exact b.sum_repr y

/-- The cone over a basis is closed. -/
theorem isClosed_inCone (hs : LinearIndepOn ℝ w (s : Set ι))
    (htop : Submodule.span ℝ (w '' s) = ⊤) : IsClosed {y | InCone w s y} := by
  obtain ⟨b, -, hb⟩ := inCone_iff_repr hs htop
  simp only [hb, Set.ofPred_forall]
  exact isClosed_iInter fun a =>
    isClosed_le continuous_const (b.coord a).continuous_of_finiteDimensional

/-- The cone is convex. -/
theorem convex_inCone (s : Finset ι) : Convex ℝ {y | InCone w s y} :=
  fun _ hy _ hy' _ _ ha hb _ => (hy.smul ha).add (hy'.smul hb)

/-- A point of the cone over a basis moved by the sum of the basis is inside. -/
theorem mem_interior_inCone (hs : LinearIndepOn ℝ w (s : Set ι))
    (htop : Submodule.span ℝ (w '' s) = ⊤) {z : Space} (hz : InCone w s z) {δ : ℝ} (hδ : 0 < δ) :
    z + δ • ∑ a ∈ s, w a ∈ interior {y | InCone w s y} := by
  classical
  obtain ⟨b, hbw, hb⟩ := inCone_iff_repr hs htop
  refine mem_interior.2 ⟨⋂ a, {y | 0 < b.coord a y},
    fun y hy => (hb y).2 fun a => (mem_iInter.1 hy a).le,
    isOpen_iInter_of_finite fun a =>
      isOpen_lt continuous_const (b.coord a).continuous_of_finiteDimensional,
    mem_iInter.2 fun a => ?_⟩
  have e : b.coord a (∑ x ∈ s, w x) = 1 := by
    rw [← Finset.sum_coe_sort, map_sum]
    simp only [← hbw, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  show 0 < b.coord a (z + δ • ∑ x ∈ s, w x)
  rw [map_add, map_smul, e, smul_eq_mul, mul_one]
  exact add_pos_of_nonneg_of_pos ((hb z).1 hz a) hδ

/-- Near each of its points the cone over a basis has interior points. -/
theorem nonempty_interior_inCone (hs : LinearIndepOn ℝ w (s : Set ι))
    (htop : Submodule.span ℝ (w '' s) = ⊤) {z : Space} (hz : InCone w s z) {U : Set Space}
    (hU : U ∈ 𝓝 z) : (interior {y | InCone w s y} ∩ U).Nonempty := by
  have hc : Filter.Tendsto (fun δ : ℝ => z + δ • ∑ a ∈ s, w a) (𝓝[>] 0) (𝓝 z) :=
    ((by fun_prop : Continuous fun δ : ℝ => z + δ • ∑ a ∈ s, w a).tendsto' 0 z
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδU, hδ⟩ := ((hc.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨_, mem_interior_inCone hs htop hz hδ, hδU⟩

variable {S : Sites ι}

namespace IsLayout

variable [DecidableEq ι] {L : Layout ι} (hL : IsLayout S L) {A : Finset ι}

include hL

/-- The simplices of a cell span. -/
theorem span_tri_eq_top (hA : IsCellSet S A) {u : Finset ι} (hu : u ∈ L.tri A) :
    Submodule.span ℝ (S.site '' u) = ⊤ :=
  ((hL.tri_isTriangulation A hA).span_eq u hu).trans hA.span_eq_top

/-- The cone over a cell is closed. -/
theorem isClosed_cell (hA : IsCellSet S A) : IsClosed {y | InCone S.site A y} := by
  have hT := hL.tri_isTriangulation A hA
  have e : {y | InCone S.site A y} = ⋃ u ∈ L.tri A, {y | InCone S.site u y} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun h => let ⟨u, hu, huy⟩ := hT.cover y h; ⟨u, hu, huy⟩,
      fun ⟨u, hu, huy⟩ => huy.mono (hT.subset u hu)⟩
  rw [e]
  exact isClosed_biUnion_finset fun u hu =>
    isClosed_inCone (hT.indep u hu) (hL.span_tri_eq_top hA hu)

/-- The cone over a cell has interior points near each of its points. -/
theorem nonempty_interior_cell (hA : IsCellSet S A) {z : Space} (hz : InCone S.site A z)
    {U : Set Space} (hU : U ∈ 𝓝 z) : (interior {y | InCone S.site A y} ∩ U).Nonempty := by
  have hT := hL.tri_isTriangulation A hA
  obtain ⟨u, hu, huz⟩ := hT.cover z hz
  refine (nonempty_interior_inCone (hT.indep u hu) (hL.span_tri_eq_top hA hu) huz hU).mono ?_
  exact inter_subset_inter_left _ (interior_mono fun y hy => hy.mono (hT.subset u hu))

/-- **The simplices of a cell around a point are connected there.** -/
theorem conn_solid (hA : IsCellSet S A) {s s' : Finset ι} (hs : s ∈ L.tri A) (hs' : s' ∈ L.tri A)
    {c : ι →₀ ℝ} (hc : IsWeights s c) (hcs' : c.support ⊆ s') :
    L.Conn S c.support (Sum.inl (A, s)) (Sum.inl (A, s')) := by
  classical
  have hT := hL.tri_isTriangulation A hA
  set z := linearCombination ℝ S.site c
  have hzs : InCone S.site s z := ⟨c, hc, rfl⟩
  have hzs' : InCone S.site s' z := ⟨c, ⟨hc.nonneg, hcs'⟩, rfl⟩
  let C : Finset ι → Set Space := fun u => {y | InCone S.site u y}
  set I := (L.tri A).filter fun u => InCone S.site u z with hI
  have hclosed : ∀ u ∈ L.tri A, IsClosed (C u) := fun u hu =>
    isClosed_inCone (hT.indep u hu) (hL.span_tri_eq_top hA hu)
  have hfar : ∀ᶠ y in 𝓝 z, ∀ u ∈ L.tri A, InCone S.site u y → u ∈ I := by
    refine (Filter.eventually_all_finset _).2 fun u hu => ?_
    by_cases h : InCone S.site u z
    · exact Filter.Eventually.of_forall fun _ _ => Finset.mem_filter.2 ⟨hu, h⟩
    · filter_upwards [(hclosed u hu).isOpen_compl.mem_nhds h] with y hy hyu
      exact absurd hyu hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hfar
  set U := Metric.ball z ε ∩ interior {y | InCone S.site A y}
  have hcov : U ⊆ ⋃ u ∈ I, C u := fun y hy => by
    obtain ⟨u, hu, huy⟩ := hT.cover y (interior_subset (s := {y | InCone S.site A y}) hy.2)
    exact mem_biUnion (hball hy.1 u hu huy) huy
  have hint : ∀ u ∈ L.tri A, InCone S.site u z → (interior (C u) ∩ U).Nonempty := fun u hu h => by
    refine (nonempty_interior_inCone (hT.indep u hu) (hL.span_tri_eq_top hA hu) h
      (Metric.ball_mem_nhds z hε)).mono fun y hy => ⟨hy.1, hy.2, ?_⟩
    exact interior_mono (fun v hv => InCone.mono hv (hT.subset u hu)) hy.1
  refine rel_of_generic (R := fun u u' => L.Conn S c.support (Sum.inl (A, u)) (Sum.inl (A, u')))
    (Metric.isOpen_ball.inter isOpen_interior)
    ((convex_ball z ε).inter (convex_inCone A).interior) I C
    (fun u hu => hclosed u (Finset.mem_filter.1 hu).1) hcov
    (A.powerset.filter fun p => p.card ≤ 2) (fun p => Submodule.span ℝ (S.site '' p)) ?_
    ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩ ?_
    (Finset.mem_filter.2 ⟨hs, hzs⟩) (Finset.mem_filter.2 ⟨hs', hzs'⟩)
    (hint s hs hzs) (hint s' hs' hzs')
  · intro p hp
    have h2 := finrank_span_finset_le_card (R := ℝ) (p.image S.site)
    rw [Finset.coe_image, Set.finrank] at h2
    have h3 := (Finset.mem_filter.1 hp).2
    have h4 : (p.image S.site).card ≤ p.card := Finset.card_image_le
    rw [finrank_space]
    omega
  · intro y _ hy u hu u' hu' hyu hyu'
    obtain ⟨hu, huz⟩ := Finset.mem_filter.1 hu
    obtain ⟨hu', huz'⟩ := Finset.mem_filter.1 hu'
    obtain ⟨d, hd, ed⟩ := hyu
    obtain ⟨d', hd', ed'⟩ := hyu'
    obtain rfl := hT.unique u hu u' hu' d d' hd hd' (ed.trans ed'.symm)
    rcases eq_or_ne u u' with rfl | hne
    · exact .refl _
    have hdsub : d.support ⊆ u ∩ u' := Finset.subset_inter hd.support_subset hd'.support_subset
    have h3 : 3 ≤ (u ∩ u').card := by
      by_contra! hlt
      refine hy (u ∩ u') (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.inter_subset_left.trans (hT.subset u hu)), by omega⟩) ?_
      exact ed ▸ InCone.mem_span ⟨d, ⟨hd.nonneg, hdsub⟩, rfl⟩
    have h4 : (u ∩ u').card < 4 := by
      refine lt_of_le_of_ne ((Finset.card_le_card Finset.inter_subset_left).trans_eq
        (hL.card_of_mem_tri hA hu)) fun h => hne ?_
      have h' : u ∩ u' = u := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hL.card_of_mem_tri hA hu, h])
      exact hT.eq_of_subset hu hu' (h' ▸ Finset.inter_subset_right)
    obtain ⟨e, he, ee⟩ := huz
    obtain ⟨e', he', ee'⟩ := huz'
    have e1 := hT.unique u hu s hs e c he hc ee
    have e2 := hT.unique u' hu' s hs e' c he' hc ee'
    refine .rel _ _ ⟨u ∩ u', ?_, Or.inl (.inner hA hu hu' hne rfl (by omega))⟩
    exact Finset.subset_inter (e1 ▸ he.support_subset) (e2 ▸ he'.support_subset)

end IsLayout

end SpineCalculus.Filling
