/-
Triangulations of graphs described by their germs.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Graphs

/-!
# Triangulations of graphs

Every triangulation of a compact polyhedron that near each of its points is a star of at most
three half lines has dimension one, and at each of its vertices as many edges as half lines.

## Main results

* `HandleCalculus.Shadow.IsLeafedGraph.exists_complex`: the triangulation with its valences.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Filter Topology Geometry Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ R : Set E} {x : E} {D : Finset E}

/-- A segment of the graph from the centre of a star runs along one of the directions. -/
theorem IsStarAt.exists_pos_smul (h : IsStarAt Γ x D) {w : E} (hw : w ≠ x)
    (hs : segment ℝ x w ⊆ Γ) : ∃ δ ∈ D, ∃ c : ℝ, 0 < c ∧ w - x = c • δ := by
  have hc : Tendsto (fun s : ℝ => x + s • (w - x)) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs', hs0⟩ := ((hc.eventually h.2).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).exists
  obtain ⟨δ, hδ, t, ht, e⟩ := hs'.1 (hs (by
    rw [segment_eq_image']
    exact ⟨s, Ioo_subset_Icc_self hs0, rfl⟩))
  have e' : t • δ = s • (w - x) := add_left_cancel e
  refine ⟨δ, hδ, t / s, div_pos (ht.lt_of_ne fun h0 => hw ?_) hs0.1, ?_⟩
  · rw [← h0, zero_smul] at e'
    exact sub_eq_zero.1 ((smul_eq_zero.1 e'.symm).resolve_left hs0.1.ne')
  · rw [div_eq_inv_mul, mul_smul, e', inv_smul_smul₀ hs0.1.ne']

/-- A triangulation of a graph has dimension at most one. -/
theorem IsLeafedGraph.card_le_two (h : IsLeafedGraph Γ R) {T : SimplicialComplex ℝ E}
    (hT : T.space = Γ) {s : Finset E} (hs : s ∈ T.faces) : s.card ≤ 2 := by
  classical
  by_contra hcon
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
  have htT := T.down_closed hs hts (Finset.card_pos.1 (by omega))
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht
  set C := convexHull ℝ (({p, q, r} : Finset E) : Set E) with hC
  have hmem : ∀ z ∈ ({p, q, r} : Finset E), z ∈ C := fun z hz => subset_convexHull ℝ _ hz
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  set m : E := (2⁻¹ : ℝ) • p + (2⁻¹ : ℝ) • q with hm
  have hmC : m ∈ C := hconv (hmem p (by simp)) (hmem q (by simp)) (by norm_num) (by norm_num)
    (by norm_num)
  set o : E := (2 / 3 : ℝ) • m + (1 / 3 : ℝ) • r with ho
  have hoC : o ∈ C := hconv hmC (hmem r (by simp)) (by norm_num) (by norm_num) (by norm_num)
  have hCΓ : C ⊆ Γ := hT ▸ T.convexHull_subset_space htT
  obtain ⟨D, hD, -, hD3, -⟩ := h.2.2 o (hCΓ hoC)
  -- the two independent vectors
  have hind := T.indep htT
  have key : ∀ a b : ℝ, a • (p - o) + b • (q - o) = 0 → a = 0 ∧ b = 0 := by
    intro a b e
    have hw : ∀ z : (({p, q, r} : Finset E) : Finset E), (if (z : E) = p then
        a * (2 / 3) - b / 3 else if (z : E) = q then b * (2 / 3) - a / 3 else -(a + b) / 3) = 0 := by
      intro z
      refine hind Finset.univ (fun z => if (z : E) = p then a * (2 / 3) - b / 3
        else if (z : E) = q then b * (2 / 3) - a / 3 else -(a + b) / 3) ?_ ?_ z (Finset.mem_univ z)
      · rw [Finset.sum_coe_sort ({p, q, r} : Finset E) (fun z =>
          if z = p then a * (2 / 3) - b / 3 else if z = q then b * (2 / 3) - a / 3
            else -(a + b) / 3), Finset.sum_insert (by simp [hpq, hpr]),
          Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
        simp [hpq.symm, hpr.symm, hqr.symm]
        ring
      · rw [Finset.weightedVSub_eq_linear_combination]
        · rw [Finset.sum_coe_sort ({p, q, r} : Finset E) (fun z =>
            (if z = p then a * (2 / 3) - b / 3 else if z = q then b * (2 / 3) - a / 3
              else -(a + b) / 3) • z), Finset.sum_insert (by simp [hpq, hpr]),
            Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
          simp [hpq.symm, hpr.symm, hqr.symm]
          rw [← e, ho, hm]
          module
        · rw [Finset.sum_coe_sort ({p, q, r} : Finset E) (fun z =>
            if z = p then a * (2 / 3) - b / 3 else if z = q then b * (2 / 3) - a / 3
              else -(a + b) / 3), Finset.sum_insert (by simp [hpq, hpr]),
            Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
          simp [hpq.symm, hpr.symm, hqr.symm]
          ring
    have h1 := hw ⟨p, by simp⟩
    have h2 := hw ⟨q, by simp⟩
    simp [hpq.symm] at h1 h2
    constructor <;> linarith
  -- four directions at the centre
  let v : Fin 4 → E := ![p, q, r, m]
  have hv : ∀ i, v i ∈ C := fun i => by
    fin_cases i <;> first | exact hmC | exact hmem _ (by simp [v])
  let α : Fin 4 → ℝ := ![1, 0, -1, 1 / 2]
  let β : Fin 4 → ℝ := ![0, 1, -1, 1 / 2]
  have hvo : ∀ i, v i - o = α i • (p - o) + β i • (q - o) := fun i => by
    fin_cases i <;> simp [v, α, β, ho, hm] <;> module
  have hne : ∀ i, v i ≠ o := fun i e => by
    have := key _ _ ((hvo i).symm.trans (sub_eq_zero.2 e))
    fin_cases i <;> norm_num [α, β] at this
  choose g hg c hc hgc using fun i =>
    hD.exists_pos_smul (hne i) ((hconv.segment_subset hoC (hv i)).trans hCΓ)
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show D.card < (Finset.univ : Finset (Fin 4)).card by simp; omega) fun i _ => hg i
  have hzero := key (c j * α i - c i * α j) (c j * β i - c i * β j) (by
    have : c j • (v i - o) - c i • (v j - o) = 0 := by
      rw [hgc i, hgc j, heq, smul_smul, smul_smul, mul_comm, sub_self]
    rw [← this, hvo i, hvo j]
    module)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  fin_cases i <;> fin_cases j <;> simp [α, β] at hzero <;>
    first | (exact hij rfl) | linarith

/-- A graph has a finite triangulation of dimension at most one with one to three edges at each
vertex, as many as there are directions. -/
theorem IsLeafedGraph.exists_complex (h : IsLeafedGraph Γ R) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = Γ ∧ (∀ s ∈ T.faces, s.card ≤ 2) ∧
      ∀ x, {x} ∈ T.faces → ∃ D : Finset E, IsStarAt Γ x D ∧
        D.card = {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
        1 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
        {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3 := by
  classical
  obtain ⟨T, hT, hTs⟩ := id h.1
  refine ⟨T, hT, hTs, fun s hs => h.card_le_two hTs hs, fun x hx => ?_⟩
  have hxΓ : x ∈ Γ :=
    hTs ▸ T.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp))
  obtain ⟨D, hD, hne, hD3, -⟩ := h.2.2 x hxΓ
  have hedge : ∀ s ∈ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}, ∃ w, w ≠ x ∧ s = {x, w} ∧
      ∃ δ ∈ D, ∃ c : ℝ, 0 < c ∧ w - x = c • δ := by
    rintro s ⟨hs, hcard, hxs⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1
      (show (s.erase x).card = 1 by rw [Finset.card_erase_of_mem hxs, hcard])
    have hw' : w ∈ s.erase x := hw ▸ Finset.mem_singleton_self w
    refine ⟨w, Finset.ne_of_mem_erase hw', ?_, hD.exists_pos_smul (Finset.ne_of_mem_erase hw') ?_⟩
    · rw [← Finset.insert_erase hxs, hw]
    · rw [← hTs]
      exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hxs)
        (subset_convexHull ℝ _ (Finset.mem_of_mem_erase hw'))).trans
          (T.convexHull_subset_space hs)
  choose! w hwx hsw dir hdir c hc hwc using hedge
  have hinj : InjOn dir {s ∈ T.faces | s.card = 2 ∧ x ∈ s} := by
    intro s hs t ht e
    by_contra hst
    set μ := min (c s) (c t) with hμ
    have hμ0 : 0 < μ := lt_min (hc s hs) (hc t ht)
    have hpt : ∀ u ∈ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}, μ ≤ c u →
        x + μ • dir u ∈ convexHull ℝ (u : Set E) := by
      intro u hu hle
      have hwu : w u ∈ u := (hsw u hu).symm.le (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hp := (convex_convexHull ℝ (u : Set E)).add_smul_sub_mem
        (subset_convexHull ℝ _ hu.2.2) (subset_convexHull ℝ _ hwu) (t := μ / c u)
        ⟨div_nonneg hμ0.le (hc u hu).le, (div_le_one (hc u hu)).2 hle⟩
      rwa [hwc u hu, smul_smul, div_mul_cancel₀ _ (hc u hu).ne'] at hp
    have hboth := T.inter_subset_convexHull hs.1 ht.1
      ⟨hpt s hs (min_le_left _ _), e ▸ hpt t ht (min_le_right _ _)⟩
    have hsub : (s : Set E) ∩ (t : Set E) ⊆ {x} := by
      rintro z ⟨hz, hz'⟩
      rw [hsw s hs] at hz
      rw [hsw t ht] at hz'
      simp only [Finset.coe_pair, mem_insert_iff, mem_singleton_iff] at hz hz'
      rcases hz with rfl | rfl
      · rfl
      · rcases hz' with h' | h'
        · exact h'
        · exact absurd (by rw [hsw s hs, hsw t ht, h']) hst
    have hx' : x + μ • dir s = x := by simpa using convexHull_mono hsub hboth
    rw [add_eq_left, smul_eq_zero] at hx'
    exact hD.1.1 (hx'.resolve_left hμ0.ne' ▸ hdir s hs)
  have himage : dir '' {s ∈ T.faces | s.card = 2 ∧ x ∈ s} = D := by
    refine Subset.antisymm (image_subset_iff.2 fun s hs => hdir s hs) fun δ hδ => ?_
    obtain ⟨f, hf, hfre⟩ : ∃ f ∈ T.faces,
        ∃ᶠ s in 𝓝[>] (0 : ℝ), x + s • δ ∈ convexHull ℝ (f : Set E) := by
      by_contra hcon
      simp only [not_exists, not_and, not_frequently] at hcon
      obtain ⟨s, hs, hsT⟩ := ((hT.eventually_all.2 hcon).and (hD.eventually_mem hδ)).exists
      rw [← hTs] at hsT
      obtain ⟨f, hf, hsf⟩ := mem_space_iff.1 hsT
      exact hs f hf hsf
    have hxf : x ∈ convexHull ℝ (f : Set E) :=
      ((f.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed).mem_of_frequently_of_tendsto hfre
        ((Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds)
    have hxmem : x ∈ f := by
      have hx2 := T.inter_subset_convexHull hx hf ⟨subset_convexHull ℝ _ (by simp), hxf⟩
      by_contra hxf'
      simp [hxf'] at hx2
    obtain ⟨s, hs, hs0⟩ := (hfre.and_eventually self_mem_nhdsWithin).exists
    have hs0' : (0 : ℝ) < s := hs0
    have hcard : f.card = 2 := by
      refine le_antisymm (h.card_le_two hTs hf) ?_
      by_contra hlt
      have hfx : f = {x} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.2 hxmem) (by simp; omega)).symm
      have hs' : x + s • δ = x := by simpa [hfx] using hs
      rw [add_eq_left, smul_eq_zero] at hs'
      exact hD.1.1 (hs'.resolve_left hs0'.ne' ▸ hδ)
    have hmem : f ∈ {s ∈ T.faces | s.card = 2 ∧ x ∈ s} := ⟨hf, hcard, hxmem⟩
    refine ⟨f, hmem, ?_⟩
    have hs' := hs
    rw [hsw f hmem, Finset.coe_pair, convexHull_pair, segment_eq_image'] at hs'
    obtain ⟨t, ht, e⟩ := hs'
    have e' : s • δ = (t * c f) • dir f := by
      rw [mul_smul, ← hwc f hmem]
      exact (add_left_cancel e).symm
    have ht0 : 0 < t * c f := by
      refine mul_pos (ht.1.lt_of_ne fun h0 => ?_) (hc f hmem)
      rw [← h0, zero_mul, zero_smul, smul_eq_zero] at e'
      exact hD.1.1 (e'.resolve_left hs0'.ne' ▸ hδ)
    refine (hD.1.2 (dir f) (hdir f hmem) δ hδ (t * c f / s) (div_pos ht0 hs0') ?_).symm
    rw [sub_zero, sub_zero, div_eq_inv_mul, mul_smul, ← e', inv_smul_smul₀ hs0'.ne']
  rw [← hinj.ncard_image, himage, ncard_coe_finset]
  exact ⟨D, hD, rfl, hne.card_pos, hD3⟩

end HandleCalculus.Shadow
