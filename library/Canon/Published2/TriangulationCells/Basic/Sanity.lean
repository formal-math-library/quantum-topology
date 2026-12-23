/-
Tests for open simplices, barycentres and the cell structure of a triangulated space.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.Superlevel
import Canon.Published2.TriangulationCells.Basic

/-!
# Tests for the simplices of a triangulation as cells

* The open simplices of a triangulation partition the space; their closures are the simplices.
* Every triangulation has a cell structure, with the closed simplices as closed cells.
* There is one barycentre for each simplex, and the barycentres are the vertices of the barycentric
  subdivision, which every triangulation has.
-/

namespace Published2.TriangulationCells.Sanity

open Set Topology AbstractSimplicialComplex

universe u

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}
  {s t : Finset (Fin T.numVertices)} {x : X}

/-! ### Open simplices -/

/-- A point lies on a closed simplex when its coordinates outside the simplex are zero. -/
theorem mem_simplex_iff : x ∈ T.simplex s ↔ (T.toHomeomorph.symm x).1 ∈ closedFace s :=
  ⟨by rintro ⟨y, hy, rfl⟩; rwa [Homeomorph.symm_apply_apply],
    fun h => ⟨_, h, T.toHomeomorph.apply_symm_apply x⟩⟩

/-- The coordinates of a point. -/
theorem coord_mem (x : X) : (T.toHomeomorph.symm x).1 ∈ stdSimplex ℝ (Fin T.numVertices) :=
  realization_subset_stdSimplex T.complex (T.toHomeomorph.symm x).2

/-- An open simplex is the closed simplex without its proper faces. -/
theorem openSimplex_eq_diff : openSimplex T s = T.simplex s \ ⋃ t ⊂ s, T.simplex t := by
  ext x
  simp only [mem_sdiff, mem_iUnion, mem_simplex_iff, not_exists]
  have h0 := (coord_mem (T := T) x).1
  constructor
  · refine fun h => ⟨⟨coord_mem x, fun i hi => ?_⟩, fun t ht hx => ?_⟩
    · exact le_antisymm (not_lt.1 fun h' => hi ((h i).1 h')) (h0 i)
    · exact ht.2 fun i hi => by_contra fun hit => ((h i).2 hi).ne' (hx.2 i hit)
  · rintro ⟨hx, h⟩ i
    refine ⟨fun hi => mem_of_mem_closedFace_of_ne_zero hx hi.ne', fun hi => ?_⟩
    refine (h0 i).lt_of_ne' fun h' => h (s.erase i) (Finset.erase_ssubset hi) ⟨hx.1, fun j hj => ?_⟩
    by_cases hji : j = i
    · rwa [hji]
    · exact hx.2 j fun hjs => hj (Finset.mem_erase.2 ⟨hji, hjs⟩)

/-- Every point lies in exactly one open simplex. -/
theorem existsUnique_openSimplex (T : TriangulationB X) (x : X) :
    ∃! s, s ∈ T.complex.faces ∧ x ∈ openSimplex T s := by
  classical
  refine ⟨Finset.univ.filter fun i => 0 < (T.toHomeomorph.symm x).1 i, ⟨?_, fun i => by simp⟩,
    fun s hs => Finset.ext fun i => by simp [← hs.2 i]⟩
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  refine T.down_closed s hs _ (fun i hi => ?_) ?_
  · exact mem_of_mem_closedFace_of_ne_zero hx (Finset.mem_filter.1 hi).2.ne'
  · by_contra h
    have h1 : ∀ i, (T.toHomeomorph.symm x).1 i = 0 := fun i => by
      by_contra hi
      exact h ⟨i, by simpa using (hx.1.1 i).lt_of_ne' hi⟩
    have h2 := hx.1.2
    simp [h1] at h2

/-- A set of vertices that is no simplex spans no open simplex. -/
theorem openSimplex_eq_empty (hs : s ∉ T.complex.faces) : openSimplex T s = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hs ?_
  obtain ⟨t, ⟨ht, hxt⟩, -⟩ := existsUnique_openSimplex T x
  rwa [show s = t from Finset.ext fun i => (hx i).symm.trans (hxt i)]

/-- The open simplex consists of the points of the singular simplex with positive coordinates. -/
theorem openSimplex_eq_image {d : ℕ} (s : T.Simplex d) :
    openSimplex T s.1 = s.toSingular '' {x | ∀ i, 0 < x i} := by
  have hcoord : ∀ x j, (T.toHomeomorph.symm (s.toSingular x)).1 (s.vertex j) = x j := fun x j => by
    rw [TriangulationB.Simplex.toSingular, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    exact s.map_vertex_apply x j
  have hrange : ∀ {i}, i ∈ s.1 → ∃ j, s.vertex j = i := fun {i} hi => by
    have := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hi)
    exact this
  ext p
  constructor
  · intro hp
    have h1 := openSimplex_eq_diff.subset hp
    obtain ⟨x, hx⟩ := s.mem_range_toSingular (mem_simplex_iff.1 h1.1)
    rw [Homeomorph.apply_symm_apply] at hx
    refine ⟨x, fun j => ?_, hx⟩
    rw [← hcoord, hx]
    exact (hp _).2 (Finset.orderEmbOfFin_mem _ _ _)
  · rintro ⟨x, hx, rfl⟩ i
    refine ⟨fun h => ?_, fun hi => ?_⟩
    · refine mem_of_mem_closedFace_of_ne_zero (mem_simplex_iff.1 ?_) h.ne'
      exact ⟨_, map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) x, rfl⟩
    · obtain ⟨j, rfl⟩ := hrange hi
      rw [hcoord]
      exact hx j

/-! ### The cell structure -/

/-- The open cells of the CW structure of a triangulated space are the open simplices. -/
theorem openCell_cwComplex {d : ℕ} (s : T.Simplex d) :
    letI := T.cwComplex
    RelCWComplex.openCell (C := (univ : Set X)) (D := ∅) d (ULift.up s) = openSimplex T s.1 := by
  rw [openSimplex_eq_image]
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hpos, -⟩ := s.cellFun_eq (Metric.ball_subset_closedBall hy)
    exact ⟨x, hpos.1 hy, hx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact s.toSingular_mem_openCell hx

/-- **Every triangulated space has the cell structure of the triangulation.** -/
theorem isCellStructure_cwComplex (T : TriangulationB X) :
    letI := T.cwComplex
    IsCellStructure T :=
  fun _ => ⟨Equiv.ulift, fun c => openCell_cwComplex c.down⟩

/-- A triangulated space is a Hausdorff space. -/
theorem t2Space (T : TriangulationB X) : T2Space X :=
  T.toHomeomorph.symm.isEmbedding.t2Space

/-- The closure of an open simplex is the closed simplex. -/
theorem closure_openSimplex {d : ℕ} (s : T.Simplex d) :
    closure (openSimplex T s.1) = T.simplex s.1 := by
  let := T.cwComplex
  have := t2Space T
  rw [← openCell_cwComplex, RelCWComplex.closure_openCell_eq_closedCell,
    TriangulationB.closedCell_cwComplex]

/-- An open cell is the closed cell without the closed cells of lower dimension. -/
theorem mem_openCell_iff [T2Space X] [CWComplex (univ : Set X)] {n : ℕ}
    {c : RelCWComplex.cell (univ : Set X) n} :
    x ∈ RelCWComplex.openCell n c ↔ x ∈ RelCWComplex.closedCell n c ∧
      ∀ m < n, ∀ j : RelCWComplex.cell (univ : Set X) m, x ∉ RelCWComplex.closedCell m j := by
  constructor
  · refine fun hx => ⟨RelCWComplex.openCell_subset_closedCell n c hx, fun m hm j hj => ?_⟩
    have hmn : ((m + 1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hm
    exact disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell hmn)
      (RelCWComplex.closedCell_subset_skeletonLT m j hj) hx
  · rintro ⟨hx, h⟩
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
    refine hx.resolve_left fun hx => ?_
    obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1
      (RelCWComplex.cellFrontier_subset_skeletonLT n c hx)
    exact h m (by exact_mod_cast hm) j (RelCWComplex.openCell_subset_closedCell m j hj)

/-- An open simplex is the closed simplex without the closed simplices of lower dimension. -/
theorem mem_openSimplex_iff (hs : s ∈ T.complex.faces) :
    x ∈ openSimplex T s ↔ x ∈ T.simplex s ∧
      ∀ t ∈ T.complex.faces, t.card < s.card → x ∉ T.simplex t := by
  constructor
  · refine fun h => ⟨(openSimplex_eq_diff.subset h).1, fun t _ hts hx => ?_⟩
    refine hts.not_ge (Finset.card_le_card fun i hi => ?_)
    exact mem_of_mem_closedFace_of_ne_zero (mem_simplex_iff.1 hx) ((h i).2 hi).ne'
  · rintro ⟨hx, h⟩
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := existsUnique_openSimplex T x
    have hts : t ⊆ s := fun i hi =>
      mem_of_mem_closedFace_of_ne_zero (mem_simplex_iff.1 hx) ((hxt i).2 hi).ne'
    rcases hts.eq_or_ssubset with rfl | hts
    · exact hxt
    · exact (h t ht (Finset.card_lt_card hts) (openSimplex_eq_diff.subset hxt).1).elim

/-- The closed cells of the cell structure of a triangulation are the closed simplices.  Conversely
the closed cells determine it: it is the CW structure in which the closed cells of dimension `n` are
the closed simplices with `n + 1` vertices. -/
theorem isCellStructure_iff_closedCell [CWComplex (univ : Set X)] :
    IsCellStructure T ↔
      (∀ n (c : RelCWComplex.cell (univ : Set X) n), ∃ s ∈ T.complex.faces,
        s.card = n.succ ∧ RelCWComplex.closedCell n c = T.simplex s) ∧
      ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (c : RelCWComplex.cell (univ : Set X) n),
        s.card = n.succ ∧ RelCWComplex.closedCell n c = T.simplex s := by
  have := t2Space T
  constructor
  · intro h
    have h1 : ∀ n (c : RelCWComplex.cell (univ : Set X) n) (s : T.Simplex n),
        RelCWComplex.openCell n c = openSimplex T s.1 →
          RelCWComplex.closedCell n c = T.simplex s.1 := fun n c s hcs => by
      rw [← RelCWComplex.closure_openCell_eq_closedCell, hcs, closure_openSimplex]
    refine ⟨fun n c => ?_, fun s hs => ?_⟩
    · obtain ⟨e, he⟩ := h n
      exact ⟨_, (e c).2.1, (e c).2.2, h1 n c _ (he c)⟩
    · have hpos := Finset.card_pos.2 (T.nonempty_of_mem s hs)
      obtain ⟨e, he⟩ := h (s.card - 1)
      let s' : T.Simplex (s.card - 1) := ⟨s, hs, (Nat.sub_add_cancel hpos).symm⟩
      refine ⟨s.card - 1, e.symm s', (Nat.sub_add_cancel hpos).symm, h1 _ _ s' ?_⟩
      rw [he, e.apply_symm_apply]
  · rintro ⟨h1, h2⟩ n
    choose e he hcard hcell using h1
    have hopen : ∀ c, RelCWComplex.openCell n c = openSimplex T (e n c) := fun c => by
      ext x
      rw [mem_openCell_iff, mem_openSimplex_iff (he n c), hcell]
      refine and_congr_right fun _ => ⟨fun h t ht htc hx => ?_, fun h m hm j hx => ?_⟩
      · obtain ⟨m, j, htm, hj⟩ := h2 t ht
        exact h m (by rw [hcard] at htc; omega) j (hj ▸ hx)
      · exact h _ (he m j) (by rw [hcard, hcard]; omega) (hcell m j ▸ hx)
    refine ⟨.ofBijective (fun c => ⟨e n c, he n c, hcard n c⟩) ⟨fun c c' hcc => ?_, fun s => ?_⟩,
      hopen⟩
    · have h3 : RelCWComplex.openCell n c = RelCWComplex.openCell n c' := by
        rw [hopen, hopen]
        exact congrArg (openSimplex T) (congrArg Subtype.val hcc)
      have h4 := RelCWComplex.eq_of_not_disjoint_openCell (j := c) (i := c') fun h => by
        rw [← h3, disjoint_self] at h
        exact (RelCWComplex.openCell_nonempty n c).ne_empty h
      exact eq_of_heq (Sigma.mk.inj h4).2
    · obtain ⟨m, c, hm, hc⟩ := h2 s.1 s.2.1
      obtain rfl : m = n := by
        have := s.2.2
        omega
      exact ⟨c, Subtype.ext (TriangulationB.eq_of_simplex_eq (he _ c) s.2.1
        ((hcell _ c).symm.trans hc))⟩

/-! ### Barycentres -/

/-- The centroid of basis vectors has equal coordinates. -/
theorem centroid_single {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) :
    (s.centroid ℝ fun i => (Pi.single i 1 : ι → ℝ)) = TriangulationB.faceBarycentre s := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  ext j
  simp [TriangulationB.faceBarycentre_apply, Pi.single_apply, Finset.sum_apply]

/-- The barycentres are those of the library. -/
theorem mem_barycentres_iff :
    x ∈ barycentres T ↔ ∃ s ∈ T.complex.faces, T.IsBarycentre s x := by
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [centroid_single (T.nonempty_of_mem s hs), funext_iff]
  simp only [TriangulationB.faceBarycentre_apply]
  constructor
  · exact fun h => ⟨_, h, T.toHomeomorph.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [Homeomorph.symm_apply_apply]

/-- The barycentre of a simplex in the sense of the library. -/
theorem isBarycentre_iff (hs : s ∈ T.complex.faces) :
    T.IsBarycentre s x ↔ x = T.barycentre s hs := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact congrArg T.toHomeomorph (Subtype.ext (funext hy))
  · rintro rfl
    exact ⟨_, fun _ => rfl, rfl⟩

/-- Every open simplex contains exactly one barycentre, that of the simplex. -/
theorem barycentres_inter_openSimplex (hs : s ∈ T.complex.faces) :
    barycentres T ∩ openSimplex T s = {T.barycentre s hs} := by
  have key : ∀ t (ht : t ∈ T.complex.faces), T.barycentre t ht ∈ openSimplex T t := fun t ht i => by
    rw [TriangulationB.barycentre, Homeomorph.symm_apply_apply]
    have : 0 < (t.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (T.nonempty_of_mem t ht).card_pos)
    by_cases hi : i ∈ t <;> simp [TriangulationB.barycentreCoord, hi, this]
  ext x
  constructor
  · rintro ⟨hx, hxs⟩
    obtain ⟨t, ht, hxt⟩ := mem_barycentres_iff.1 hx
    obtain rfl := (isBarycentre_iff ht).1 hxt
    obtain rfl : t = s := Finset.ext fun i => (key t ht i).symm.trans (hxs i)
    rfl
  · rintro rfl
    exact ⟨mem_barycentres_iff.2 ⟨s, hs, (isBarycentre_iff hs).2 rfl⟩, key s hs⟩

/-- There are as many barycentres as simplices. -/
theorem ncard_barycentres (T : TriangulationB X) :
    (barycentres T).ncard = T.complex.faces.ncard := by
  refine (ncard_congr (fun s hs => T.barycentre s hs) (fun s hs => ?_) (fun s t hs ht h => ?_)
    fun x hx => ?_).symm
  · exact mem_barycentres_iff.2 ⟨s, hs, (isBarycentre_iff hs).2 rfl⟩
  · have h1 := (barycentres_inter_openSimplex hs).ge rfl
    have h2 := (barycentres_inter_openSimplex ht).ge rfl
    beta_reduce at h
    rw [h] at h1
    exact Finset.ext fun i => (h1.2 i).symm.trans (h2.2 i)
  · obtain ⟨s, hs, hx⟩ := mem_barycentres_iff.1 hx
    exact ⟨s, hs, ((isBarycentre_iff hs).1 hx).symm⟩

/-! ### The barycentric subdivision -/

/-- The realisation of the chains of simplices is mapped bijectively onto that of the complex by
sending a simplex, as a vertex, to its barycentre. -/
theorem bijOn_chains {m : ℕ} (T : TriangulationB X) (b : Fin m ≃ T.complex.faces) :
    BijOn (fun y : Fin m → ℝ => ∑ i, y i • TriangulationB.faceBarycentre (b i).1)
      (⋃ s ∈ {s : Finset (Fin m) | s.image (fun i => (b i).1) ∈
        (DefectTQFT.barycentricSubdivision T.complex.toPreAbstractSimplicialComplex).faces},
        closedFace s) T.complex.stdRealization := by
  have hβ : Function.Injective fun i => (b i).1 := Subtype.val_injective.comp b.injective
  let D := TriangulationB.derivedNeighbourhood T.complex univ
  have hD : ∀ c, c ∈ (DefectTQFT.barycentricSubdivision
      T.complex.toPreAbstractSimplicialComplex).faces ↔ c ∈ D.faces := fun c =>
    and_congr_right fun _ => and_congr
      (forall₂_congr fun σ _ => ⟨fun h => ⟨h, (T.nonempty_of_mem σ h).imp fun _ hv =>
        ⟨hv, trivial⟩⟩, And.left⟩)
      ⟨fun h σ hσ τ hτ => h.total hσ hτ, fun h σ hσ τ hτ _ => h σ hσ τ hτ⟩
  let w : (Fin m → ℝ) → Finset (Fin T.numVertices) → ℝ := fun y => ∑ i, y i • Pi.single (b i).1 1
  have hw : ∀ y i, w y (b i).1 = y i := fun y i => by
    simp [w, Finset.sum_apply, Pi.single_apply, hβ.eq_iff]
  have hw0 : ∀ y σ, (∀ i, (b i).1 = σ → y i = 0) → w y σ = 0 := fun y σ h => by
    rw [show w y σ = ∑ i, (y i • Pi.single (b i).1 (1 : ℝ) : Finset (Fin T.numVertices) → ℝ) σ from
      Finset.sum_apply _ _ _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply, Pi.single_apply]
    split_ifs with hi
    · rw [h i hi.symm, zero_smul]
    · rw [smul_zero]
  have hsum : ∀ y, ∑ σ, w y σ = ∑ i, y i := fun y => by
    simp only [w, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  have hP : ∀ y, ∑ i, y i • TriangulationB.faceBarycentre (b i).1 =
      Fintype.linearCombination ℝ TriangulationB.faceBarycentre (w y) := fun y => by
    simp [w, map_sum, Fintype.linearCombination_apply_single]
  have hmem : ∀ {y : Fin m → ℝ} {s : Finset (Fin m)}, y ∈ closedFace s →
      w y ∈ closedFace (s.image fun i => (b i).1) := fun {y s} hy => by
    refine ⟨⟨fun σ => ?_, (hsum y).trans hy.1.2⟩, fun σ hσ => hw0 y σ fun i hi => hy.2 i fun his =>
      hσ (Finset.mem_image.2 ⟨i, his, hi⟩)⟩
    by_cases h : ∃ i, (b i).1 = σ
    · obtain ⟨i, rfl⟩ := h
      exact (hy.1.1 i).trans_eq (hw y i).symm
    · exact (hw0 y σ fun i hi => (h ⟨i, hi⟩).elim).ge
  have hreal := TriangulationB.iUnion_convexHull_faceBarycentre T.complex univ
  refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_, fun z hz => ?_⟩
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    refine (hreal.le (mem_iUnion₂.2 ⟨_, (hD _).1 hs, ?_⟩)).1
    beta_reduce
    rw [hP, ← TriangulationB.linearCombination_image_closedFace]
    exact ⟨_, hmem hys, rfl⟩
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
    beta_reduce at hyz
    rw [hP, hP] at hyz
    have h1 := TriangulationB.injOn_linearCombination_faceBarycentre T.complex univ
      (mem_iUnion₂.2 ⟨_, (hD _).1 hs, hmem hys⟩) (mem_iUnion₂.2 ⟨_, (hD _).1 ht, hmem hzt⟩) hyz
    exact funext fun i => by rw [← hw y, h1, hw]
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hreal.ge ⟨hz, by
      rw [compl_univ, indicator_empty]
      exact norm_zero.trans_le (norm_nonneg _)⟩)
    rw [← TriangulationB.linearCombination_image_closedFace] at hzc
    obtain ⟨v, hv, rfl⟩ := hzc
    have hwv : w (fun i => v (b i).1) = v := funext fun σ => by
      by_cases h : ∃ i, (b i).1 = σ
      · obtain ⟨i, rfl⟩ := h
        exact hw _ i
      · rw [hw0 _ σ fun i hi => (h ⟨i, hi⟩).elim]
        exact (hv.2 σ fun hσ => h ⟨b.symm ⟨σ, (hc.2.1 σ hσ).1⟩, by simp⟩).symm
    have himage : (Finset.univ.filter fun i => (b i).1 ∈ c).image (fun i => (b i).1) = c := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
        fun hσ => ⟨b.symm ⟨σ, (hc.2.1 σ hσ).1⟩, by simpa, by simp⟩⟩
    refine ⟨fun i => v (b i).1, mem_iUnion₂.2 ⟨Finset.univ.filter fun i => (b i).1 ∈ c, ?_,
      ⟨⟨fun i => hv.1.1 _, ?_⟩, fun i hi => hv.2 _ fun h => hi (by simpa using h)⟩⟩, ?_⟩
    · exact (congrArg (· ∈ _) himage).mpr ((hD c).2 hc)
    · rw [← hsum, hwv]
      exact hv.1.2
    · beta_reduce
      rw [hP, hwv]

/-- **Every triangulation has a barycentric subdivision.** -/
theorem exists_isBarycentricSubdivision (T : TriangulationB X) :
    ∃ S : TriangulationB X, IsBarycentricSubdivision S T := by
  obtain ⟨m, ⟨b⟩⟩ := Finite.exists_equiv_fin T.complex.faces
  let F : Set (Finset (Fin m)) := {s | s.image (fun i => (b.symm i).1) ∈
    (DefectTQFT.barycentricSubdivision T.complex.toPreAbstractSimplicialComplex).faces}
  have hF : IsCompact (⋃ s ∈ F, closedFace s) :=
    (toFinite F).isCompact_biUnion fun s _ => isCompact_closedFace s
  have := isCompact_iff_compactSpace.1 hF
  let e := BijOn.equiv _ (bijOn_chains T b.symm)
  have he : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  let S : TriangulationB X :=
    { numVertices := m
      faces := F
      nonempty_of_mem := fun s hs => Finset.image_nonempty.1 hs.1
      down_closed := fun s hs t hts ht =>
        ((DefectTQFT.barycentricSubdivision T.complex.toPreAbstractSimplicialComplex)
          |>.isRelLowerSet_faces hs).2 (Finset.image_subset_image hts)
            (ht.image fun i => (b.symm i).1)
      singleton_mem := fun i => ⟨by simp, by simp, by simp⟩
      toHomeomorph := (he.homeoOfEquivCompactToT2).trans T.toHomeomorph }
  refine ⟨S, b.symm, fun s => Iff.rfl, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := S.toHomeomorph.surjective x
  rw [S.toHomeomorph.symm_apply_apply]
  have h : (e y).1 = ∑ i, y.1 i • TriangulationB.faceBarycentre (b.symm i).1 := rfl
  refine (congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)).trans (h.trans ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [centroid_single (T.nonempty_of_mem _ (b.symm i).2)]

variable {S : TriangulationB X}

/-- Every simplex of the subdivision lies in a simplex of the triangulation. -/
theorem exists_simplex_subset (h : IsBarycentricSubdivision S T) {s : Finset (Fin S.numVertices)}
    (hs : s ∈ S.complex.faces) : ∃ t ∈ T.complex.faces, S.simplex s ⊆ T.simplex t := by
  obtain ⟨b, hb, hx⟩ := h
  obtain ⟨h1, h2, h3⟩ := (hb s).1 hs
  obtain ⟨t, ht, hmax⟩ := Finset.exists_maximal h1
  refine ⟨t, h2 t ht, fun x hxs => mem_simplex_iff.2 ?_⟩
  have hy := mem_simplex_iff.1 hxs
  have hsum := hx x
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hy.2 i hi, zero_smul]] at hsum
  rw [hsum]
  refine (convex_closedFace t).sum_mem (fun i _ => hy.1.1 i) ?_ fun i hi => ?_
  · rw [← hy.1.2]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi
  · have hi' : (b i).1 ∈ s.image fun i => (b i).1 := Finset.mem_image_of_mem _ hi
    rw [centroid_single (T.nonempty_of_mem _ (b i).2)]
    refine closedFace_mono ?_ (TriangulationB.faceBarycentre_mem_closedFace
      (T.nonempty_of_mem _ (b i).2))
    exact (h3.total hi' ht).elim id fun h => hmax hi' h

/-- The vertices of the subdivision are the barycentres. -/
theorem barycentres_eq_vertices (h : IsBarycentricSubdivision S T) :
    barycentres T = ⋃ v, S.simplex {v} := by
  obtain ⟨b, -, hx⟩ := h
  have key : ∀ x v, (S.toHomeomorph.symm x).1 = Pi.single v 1 →
      (T.toHomeomorph.symm x).1 =
        (b v).1.centroid ℝ fun i => (Pi.single i 1 : Fin T.numVertices → ℝ) := fun x v hv => by
    rw [hx, hv, Finset.sum_eq_single v (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
      fun h => (h (Finset.mem_univ v)).elim, Pi.single_eq_same, one_smul]
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    let v := b.symm ⟨t, ht⟩
    have hv := single_mem_closedFace (Finset.mem_singleton_self v)
    let y : S.complex.stdRealization := ⟨_, closedFace_subset_realization _ (S.singleton_mem v) hv⟩
    refine ⟨v, y, hv, T.toHomeomorph.symm.injective (Subtype.ext ?_)⟩
    rw [hxt, key _ v (congrArg Subtype.val (S.toHomeomorph.symm_apply_apply y)),
      Equiv.apply_symm_apply]
  · rintro ⟨v, hv⟩
    refine ⟨(b v).1, (b v).2, key x v ?_⟩
    have hv := mem_simplex_iff.1 hv
    have h0 : ∀ i, i ≠ v → (S.toHomeomorph.symm x).1 i = 0 := fun i hi =>
      hv.2 i (by rwa [Finset.mem_singleton])
    have h1 := hv.1.2
    rw [Finset.sum_eq_single v (fun i _ hi => h0 i hi) fun h => (h (Finset.mem_univ v)).elim] at h1
    ext i
    by_cases hi : i = v
    · rw [hi, h1, Pi.single_eq_same]
    · rw [h0 i hi, Pi.single_eq_of_ne hi]

/-- The subdivision has a vertex for every simplex. -/
theorem numVertices_eq (h : IsBarycentricSubdivision S T) :
    S.numVertices = T.complex.faces.ncard := by
  obtain ⟨b, -⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr b, Nat.card_fin]

/-- The vertices are the simplices of dimension zero. -/
noncomputable def vertexEquiv (T : TriangulationB X) : Fin T.numVertices ≃ T.Simplex 0 :=
  .ofBijective (fun v => ⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩)
    ⟨fun v w h => Finset.singleton_injective (congrArg Subtype.val h), fun s => by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
      exact ⟨v, Subtype.ext hv.symm⟩⟩

/-- A triangulation with an edge has more simplices than vertices. -/
theorem numVertices_lt (hs : s ∈ T.complex.faces) (h : 1 < s.card) :
    T.numVertices < T.complex.faces.ncard := by
  have h1 : range (fun v : Fin T.numVertices => ({v} : Finset (Fin T.numVertices))) ⊂
      T.complex.faces := by
    refine ssubset_of_subset_of_ne (range_subset_iff.2 T.singleton_mem) fun h' => ?_
    obtain ⟨v, rfl⟩ := h'.ge hs
    simp at h
  have h2 := ncard_lt_ncard h1
  rwa [← Nat.card_coe_set_eq, Nat.card_range_of_injective Finset.singleton_injective,
    Nat.card_fin] at h2

/-- A triangulation with an edge is not its own barycentric subdivision. -/
theorem not_isBarycentricSubdivision_self (hs : s ∈ T.complex.faces) (h : 1 < s.card) :
    ¬ IsBarycentricSubdivision T T := fun h' =>
  (numVertices_lt hs h).ne (numVertices_eq h')

/-- The cell structure of the subdivision is not that of the triangulation. -/
theorem not_isCellStructure_cwComplex (hS : IsBarycentricSubdivision S T)
    (hs : s ∈ T.complex.faces) (h : 1 < s.card) :
    letI := S.cwComplex
    ¬ IsCellStructure T := by
  intro h'
  obtain ⟨e, -⟩ := h' 0
  have h1 := Nat.card_congr
    (((vertexEquiv S).trans Equiv.ulift.symm).trans (e.trans (vertexEquiv T).symm))
  rw [Nat.card_fin, Nat.card_fin, numVertices_eq hS] at h1
  exact (numVertices_lt hs h).ne' h1

/-! ### The segment -/

/-- The segment, triangulated by an edge with its two ends. -/
noncomputable def edge :
    TriangulationB (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization :=
  .ofHomeomorph ⊤ (.refl _)

/-- The open edge consists of the points with two positive coordinates. -/
theorem openSimplex_edge :
    openSimplex edge ({0, 1} : Finset (Fin 2)) = {x | 0 < x.1 0 ∧ 0 < x.1 1} := by
  ext x
  change (∀ i : Fin 2, 0 < x.1 i ↔ i ∈ ({0, 1} : Finset (Fin 2))) ↔ _
  simp [Fin.forall_fin_two]

/-- The barycentres are the two ends and the midpoint. -/
theorem barycentres_edge : barycentres edge = {x | x.1 0 = 0 ∨ x.1 0 = 1 / 2 ∨ x.1 0 = 1} := by
  ext x
  have h1 : x.1 0 + x.1 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact (realization_subset_stdSimplex _ x.2).2
  have hb : x ∈ barycentres edge ↔ ∃ s : Finset (Fin 2), s.Nonempty ∧
      ∀ i : Fin 2, x.1 i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 :=
    mem_barycentres_iff.trans ⟨by rintro ⟨s, hs, y, hy, rfl⟩; exact ⟨s, hs, hy⟩,
      fun ⟨s, hs, h⟩ => ⟨s, hs, x, h, rfl⟩⟩
  rw [hb]
  constructor
  · rintro ⟨s, hs, hx⟩
    have h2 := hx 0
    have h4 : s.card ≤ 2 := Finset.card_le_univ s
    have h3 : 0 < s.card := hs.card_pos
    split_ifs at h2
    · interval_cases s.card
      · exact .inr (.inr (by simpa using h2))
      · exact .inr (.inl (by simpa using h2))
    · exact .inl h2
  · rintro (h0 | h0 | h0)
    · have : x.1 1 = 1 := by linarith
      exact ⟨{1}, Finset.singleton_nonempty _, Fin.forall_fin_two.2 (by simp [h0, this])⟩
    · have : x.1 1 = 1 / 2 := by linarith
      exact ⟨{0, 1}, Finset.insert_nonempty _ _, Fin.forall_fin_two.2 (by simp [h0, this])⟩
    · have : x.1 1 = 0 := by linarith
      exact ⟨{0}, Finset.singleton_nonempty _, Fin.forall_fin_two.2 (by simp [h0, this])⟩

end Published2.TriangulationCells.Sanity
