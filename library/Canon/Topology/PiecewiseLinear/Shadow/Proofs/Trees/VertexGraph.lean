/-
The graphs in the walls around the four-cells.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.BlockTrees

/-!
# The graph of a vertex

The trees of the edges at a vertex make up a graph with at most three edges at a point, in the
union of their three-cells, which collapses onto it.

## Main results

* `HandleCalculus.Shadow.BlockDecomposition.isLeafedGraph_vertexGraph`: the graph.
* `HandleCalculus.Shadow.BlockDecomposition.vertexWall_collapses`: the collapse.
* `HandleCalculus.Shadow.BlockDecomposition.cell_collapses_centre`: a disc collapses onto its
  centre.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Filter Topology Geometry Geometry.SimplicialComplex
open Canon (coneOver halfSpaceInter)
open Canon.GluingSpines

/-- A cube collapses onto its centre. -/
theorem polyhedronCollapses_cube (n : ℕ) :
    PolyhedronCollapses (Icc (-1 : Fin n → ℝ) 1) {0} := by
  have h := polyhedronCollapses_halfSpaceInter (cubeForms n 1) (a := 0)
    (mem_cubeForms_iff.2.1.2 fun j => by simp) (isBounded_cubeForms n zero_le_one)
    (P := ∅) (by simpa using isCompactPolyhedron_finset (∅ : Finset (Fin n → ℝ))) (by simp)
  rw [show insert (0 : Fin n → ℝ) (coneOver 0 (∅ : Set (Fin n → ℝ))) = {0} by simp [coneOver],
    show halfSpaceInter (cubeForms n 1) = Icc (-1 : Fin n → ℝ) 1 by
      ext z
      rw [mem_cubeForms_iff.1]
      simp [Pi.le_def, forall_and, abs_le]] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W N : Set E}

namespace BlockDecomposition

variable (B : BlockDecomposition W N)

/-- The edges at a vertex. -/
abbrev EdgesAt (v : E) : Type _ :=
  {e : Finset E // e ∈ B.simplices ∧ e.card = 2 ∧ v ∈ e}

/-- The union of the trees of the edges at a vertex. -/
def vertexGraph (T : Finset E → Set E) (v : E) : Set E :=
  ⋃ e : B.EdgesAt v, T e

/-- The union of the three-cells of the edges at a vertex. -/
def vertexWall (v : E) : Set E :=
  ⋃ e : B.EdgesAt v, B.cell e

instance finite_edgesAt (v : E) : Finite (B.EdgesAt v) :=
  Finite.of_injective (fun e : B.EdgesAt v => (⟨e.1, e.2.1⟩ : ↥B.simplices))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- A triangle at a vertex has an edge at it. -/
theorem exists_edgeAt {t : Finset E} (ht : t ∈ B.simplices) (hc : t.card = 3) {v : E}
    (hv : v ∈ t) : ∃ e : B.EdgesAt v, (e : Finset E) ⊂ t := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (t.erase v).card by
    rw [Finset.card_erase_of_mem hv]; omega)
  obtain ⟨hav, hat⟩ := Finset.mem_erase.1 ha
  have hsub : ({v, a} : Finset E) ⊆ t := Finset.insert_subset hv (Finset.singleton_subset_iff.2 hat)
  refine ⟨⟨{v, a}, B.down_closed t ht _ hsub (Finset.insert_nonempty _ _),
    Finset.card_pair (Ne.symm hav), Finset.mem_insert_self _ _⟩, hsub, fun h => ?_⟩
  have h' : t.card ≤ ({v, a} : Finset E).card := Finset.card_le_card h
  have h2 := Finset.card_le_two (a := v) (b := a)
  omega

variable {B} {ψ : Finset E → (Fin 2 → ℝ) → E} {T : Finset E → Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An edge at a triangle is smaller. -/
theorem ssubset_of_card {e t : Finset E} (h : e ⊆ t) (hc : e.card = 2) (hc' : t.card = 3) :
    e ⊂ t :=
  h.ssubset_of_ne fun h' => by rw [h'] at hc; omega

/-- Trees of different edges meet only in the centre of the triangle on them. -/
theorem IsEdgeTree.eq_centre {e e' : Finset E} (h : B.IsEdgeTree ψ e (T e))
    (h' : B.IsEdgeTree ψ e' (T e')) (he : e ∈ B.simplices) (he' : e' ∈ B.simplices)
    (hc : e.card = 2) (hc' : e'.card = 2) (hne : e ≠ e') {x : E} (hx : x ∈ T e) (hx' : x ∈ T e') :
    ∃ t ∈ B.simplices, t.card = 3 ∧ e ⊂ t ∧ e' ⊂ t ∧ x = ψ t 0 := by
  obtain ⟨t, ht, htc, het, het', hxt⟩ :=
    B.exists_common_triangle he he' hc hc' hne (h.subset hx) (h'.subset hx')
  refine ⟨t, ht, htc, ssubset_of_card het hc htc, ssubset_of_card het' hc' htc, ?_⟩
  have hmem : x ∈ T e ∩ B.cell t := ⟨hx, hxt⟩
  rwa [h.inter_cell t ht (ssubset_of_card het hc htc)] at hmem

variable (hT : ∀ e ∈ B.simplices, e.card = 2 → B.IsEdgeTree ψ e (T e))

include hT

/-- In the cell of an edge at a vertex the graph of the vertex is the tree of the edge. -/
theorem vertexGraph_inter_cell {v : E} (e : B.EdgesAt v) :
    B.vertexGraph T v ∩ B.cell e = T e := by
  refine subset_antisymm ?_ fun x hx =>
    ⟨mem_iUnion.2 ⟨e, hx⟩, (hT e e.2.1 e.2.2.1).subset hx⟩
  rintro x ⟨hx, hxe⟩
  obtain ⟨e', hx'⟩ := mem_iUnion.1 hx
  by_cases hee : (e' : Finset E) = e
  · rwa [hee] at hx'
  obtain ⟨t, ht, htc, het', het, hxt⟩ := B.exists_common_triangle e'.2.1 e.2.1 e'.2.2.1 e.2.2.1
    hee ((hT e' e'.2.1 e'.2.2.1).subset hx') hxe
  have h1 : x ∈ T e' ∩ B.cell t := ⟨hx', hxt⟩
  rw [(hT e' e'.2.1 e'.2.2.1).inter_cell t ht (ssubset_of_card het' e'.2.2.1 htc)] at h1
  rw [mem_singleton_iff] at h1
  subst h1
  have h2 : ψ t 0 ∈ T e ∩ B.cell t := by
    rw [(hT e e.2.1 e.2.2.1).inter_cell t ht (ssubset_of_card het e.2.2.1 htc)]
    exact mem_singleton _
  exact h2.1

/-- The trees at a vertex make up a graph with at most three edges at a point. -/
theorem isLeafedGraph_vertexGraph [FiniteDimensional ℝ E] (v : E) :
    IsLeafedGraph (B.vertexGraph T v) ∅ := by
  classical
  refine ⟨isCompactPolyhedron_iUnion fun e => (hT e e.2.1 e.2.2.1).graph.1, empty_subset _,
    fun x hx => ?_⟩
  obtain ⟨e, hxe⟩ := mem_iUnion.1 hx
  have hTe := hT e e.2.1 e.2.2.1
  have hclosed : ∀ f : B.EdgesAt v, IsClosed (T f) := fun f =>
    (isCompact_of_isCompactPolyhedron (hT f f.2.1 f.2.2.1).graph.1).isClosed
  -- the edges through the point
  have hloc : ∀ᶠ y in 𝓝 x, ∀ f : B.EdgesAt v, y ∈ T f → x ∈ T f :=
    eventually_all.2 fun f => by
      by_cases hf : x ∈ T f
      · exact Eventually.of_forall fun y _ => hf
      · filter_upwards [(hclosed f).isOpen_compl.mem_nhds hf] with y hy hy'
        exact absurd hy' hy
  by_cases hcentre : ∀ t ∈ B.simplices, (e : Finset E) ⊂ t → ψ t 0 ≠ x
  · obtain ⟨D, hD, hne, h3, -⟩ := hTe.graph.2.2 x hxe
    refine ⟨D, hD.congr ?_, hne, h3, fun h => absurd h (notMem_empty x)⟩
    filter_upwards [hloc] with y hy
    refine ⟨fun hyv => ?_, fun hy' => mem_iUnion.2 ⟨e, hy'⟩⟩
    obtain ⟨f, hyf⟩ := mem_iUnion.1 hyv
    by_cases hfe : (f : Finset E) = e
    · rwa [hfe] at hyf
    obtain ⟨t, ht, -, het, -, hxt⟩ := hTe.eq_centre (hT f f.2.1 f.2.2.1) e.2.1 f.2.1
      e.2.2.1 f.2.2.1 (Ne.symm hfe) hxe (hy f hyf)
    exact absurd hxt.symm (hcentre t ht het)
  push Not at hcentre
  obtain ⟨t, ht, het, rfl⟩ := hcentre
  have htc : t.card = 3 := by
    have := Finset.card_lt_card het
    have := B.card_le t ht
    have := e.2.2.1
    omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show (t \ e).card = 1 by
    rw [Finset.card_sdiff_of_subset het.subset, htc, e.2.2.1])
  have hbt : b ∈ t ∧ b ∉ (e : Finset E) :=
    Finset.mem_sdiff.1 (hb ▸ Finset.mem_singleton_self b)
  have hsub : ({v, b} : Finset E) ⊆ t :=
    Finset.insert_subset (het.subset e.2.2.2) (Finset.singleton_subset_iff.2 hbt.1)
  have hvb : v ≠ b := fun h => hbt.2 (h ▸ e.2.2.2)
  let e' : B.EdgesAt v := ⟨{v, b}, B.down_closed t ht _ hsub (Finset.insert_nonempty _ _),
    Finset.card_pair hvb, Finset.mem_insert_self _ _⟩
  have het' : (e' : Finset E) ⊂ t := ssubset_of_card hsub e'.2.2.1 htc
  have hee' : (e : Finset E) ≠ e' := fun h => hbt.2 (h ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b))
  have hTe' := hT e' e'.2.1 e'.2.2.1
  have hxe' : ψ t 0 ∈ T e' := (hTe'.inter_cell t ht het' ▸ mem_singleton (ψ t 0) :
    ψ t 0 ∈ T e' ∩ B.cell t).1
  obtain ⟨D, hD, hne, -, hleaf⟩ := hTe.graph.2.2 _ hxe
  obtain ⟨D', hD', -, -, hleaf'⟩ := hTe'.graph.2.2 _ hxe'
  have hxt : ψ t 0 ∈ B.cell t := (hTe.inter_cell t ht het ▸ mem_singleton (ψ t 0) :
    ψ t 0 ∈ T e ∩ B.cell t).2
  obtain ⟨hu, hdis⟩ := hD.union hD' (Eventually.of_forall fun y hy hy' => by
    obtain ⟨t', ht', htc', h1, h2, rfl⟩ :=
      hTe.eq_centre hTe' e.2.1 e'.2.1 e.2.2.1 e'.2.2.1 hee' hy hy'
    suffices t' = t by rw [this]
    refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by omega)).symm
    by_cases hze : z ∈ (e : Finset E)
    · exact h1.subset hze
    · have hzb : z ∈ ({b} : Finset E) := hb ▸ Finset.mem_sdiff.2 ⟨hz, hze⟩
      exact h2.subset (Finset.mem_insert_of_mem hzb))
  refine ⟨_, hu.congr ?_, hne.mono Finset.subset_union_left, ?_,
    fun h => absurd h (notMem_empty _)⟩
  · filter_upwards [hloc] with y hy
    refine ⟨fun hyv => ?_, fun hy' => mem_iUnion.2 (hy'.elim (⟨e, ·⟩) (⟨e', ·⟩))⟩
    obtain ⟨f, hyf⟩ := mem_iUnion.1 hyv
    by_cases hfe : (f : Finset E) = e
    · exact Or.inl (hfe ▸ hyf)
    refine Or.inr ?_
    suffices (f : Finset E) = e' by rwa [← this]
    -- the triangle at the point is `t`
    obtain ⟨t', ht', htc', -, hft', hxt'⟩ := hTe.eq_centre (hT f f.2.1 f.2.2.1) e.2.1 f.2.1
      e.2.2.1 f.2.2.1 (Ne.symm hfe) hxe (hy f hyf)
    have hft : (f : Finset E) ⊂ t := by
      by_contra hcon
      have hne' : t ≠ t' := fun h => hcon (h ▸ hft')
      refine disjoint_left.1 (B.disjoint_triangles ht ht' htc htc' hne') hxt ?_
      rw [hxt']
      exact ((hT f f.2.1 f.2.2.1).inter_cell t' ht' hft' ▸ mem_singleton (ψ t' 0) :
        ψ t' 0 ∈ T f ∩ B.cell t').2
    have hbf : b ∈ (f : Finset E) := by
      by_contra hbf
      refine hfe (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [f.2.2.1, e.2.2.1]))
      by_contra hze
      have hzb : z ∈ ({b} : Finset E) := hb ▸ Finset.mem_sdiff.2 ⟨hft.subset hz, hze⟩
      exact hbf (Finset.mem_singleton.1 hzb ▸ hz)
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset f.2.2.2 (Finset.singleton_subset_iff.2 hbf))
      (by rw [Finset.card_pair hvb, f.2.2.1])).symm
  · rw [Finset.card_union_of_disjoint hdis, hleaf ⟨t, ht, het, rfl⟩,
      hleaf' ⟨t, ht, het', rfl⟩]
    norm_num

omit hT

/-- A disc collapses onto its centre. -/
theorem cell_collapses_centre (hψ : ∀ t ∈ B.simplices, t.card = 3 →
      IsPLEmbeddingOn (Icc (-1) 1) (ψ t) ∧ ψ t '' Icc (-1) 1 = B.cell t)
    {t : Finset E} (ht : t ∈ B.simplices) (hc : t.card = 3) :
    PolyhedronCollapses (B.cell t) {ψ t 0} := by
  have h := polyhedronCollapses_image (hψ t ht hc).1 subset_rfl (polyhedronCollapses_cube 2)
  rwa [(hψ t ht hc).2, image_singleton] at h

include hT

/-- The wall around a four-cell collapses onto the graph of its vertex. -/
theorem vertexWall_collapses [FiniteDimensional ℝ E] (hψ : ∀ t ∈ B.simplices, t.card = 3 →
      IsPLEmbeddingOn (Icc (-1) 1) (ψ t) ∧ ψ t '' Icc (-1) 1 = B.cell t) (v : E) :
    PolyhedronCollapses (B.vertexWall v) (B.vertexGraph T v) := by
  classical
  let τ := {t : Finset E // t ∈ B.simplices ∧ t.card = 3 ∧ v ∈ t}
  have : Finite τ := Finite.of_injective (fun t : τ => (⟨t.1, t.2.1⟩ : ↥B.simplices))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
  have h1 := polyhedronCollapses_iUnion (ι := B.EdgesAt v)
    (fun e => (hT e e.2.1 e.2.2.1).collapses) (A := ∅)
    (by simpa using isCompactPolyhedron_finset (∅ : Finset E)) (by simp) (by
      intro e f hef x hx
      obtain ⟨t, ht, htc, het, -, hxt⟩ := B.exists_common_triangle e.2.1 f.2.1 e.2.2.1 f.2.2.1
        (fun h => hef (Subtype.ext h)) hx.1 hx.2
      exact Or.inr (mem_iUnion.2 ⟨⟨t, ht, ssubset_of_card het e.2.2.1 htc⟩, hxt⟩))
  have hA := (isLeafedGraph_vertexGraph hT v).1
  have hcentre : ∀ t : τ, ψ t.1 0 ∈ B.vertexGraph T v := fun t => by
    obtain ⟨e, het⟩ := B.exists_edgeAt t.2.1 t.2.2.1 t.2.2.2
    exact mem_iUnion.2 ⟨e, ((hT e e.2.1 e.2.2.1).inter_cell t.1 t.2.1 het ▸
      mem_singleton (ψ t.1 0) : ψ t.1 0 ∈ T e ∩ B.cell t.1).1⟩
  have h2 := polyhedronCollapses_iUnion (ι := τ)
    (fun t => cell_collapses_centre hψ t.2.1 t.2.2.1) hA (by
      rintro t x ⟨hxt, hxv⟩
      obtain ⟨e, hxe⟩ := mem_iUnion.1 hxv
      by_cases het : (e : Finset E) ⊆ t.1
      · exact (hT e e.2.1 e.2.2.1).inter_cell t.1 t.2.1 (ssubset_of_card het e.2.2.1 t.2.2.1) ▸
          ⟨hxe, hxt⟩
      · refine absurd ((hT e e.2.1 e.2.2.1).subset hxe) (disjoint_left.1
          (B.disjoint_cell t.1 t.2.1 e e.2.1 fun hu => het ?_) hxt)
        rw [← Finset.union_eq_left]
        refine (Finset.eq_of_subset_of_card_le Finset.subset_union_left ?_).symm
        rw [t.2.2.1]
        exact B.card_le _ hu)
    (by
      intro t s hts x hx
      exact absurd hx.2 (disjoint_left.1 (B.disjoint_triangles t.2.1 s.2.1 t.2.2.1 s.2.2.1
        fun h => hts (Subtype.ext h)) hx.1))
  have hmid : (∅ : Set E) ∪ ⋃ e : B.EdgesAt v,
      (T e ∪ ⋃ t : {t // t ∈ B.simplices ∧ (e : Finset E) ⊂ t}, B.cell t) =
      B.vertexGraph T v ∪ ⋃ t : τ, B.cell t.1 := by
    ext x
    simp only [empty_union, vertexGraph, mem_union, mem_iUnion]
    constructor
    · rintro ⟨e, hx | ⟨t, hx⟩⟩
      · exact Or.inl ⟨e, hx⟩
      · have hlt := Finset.card_lt_card t.2.2
        have hle := B.card_le _ t.2.1
        have he2 := e.2.2.1
        exact Or.inr ⟨⟨t.1, t.2.1, by omega, t.2.2.subset e.2.2.2⟩, hx⟩
    · rintro (⟨e, hx⟩ | ⟨t, hx⟩)
      · exact ⟨e, Or.inl hx⟩
      · obtain ⟨e, het⟩ := B.exists_edgeAt t.2.1 t.2.2.1 t.2.2.2
        exact ⟨e, Or.inr ⟨⟨t.1, t.2.1, het⟩, hx⟩⟩
  have hend : B.vertexGraph T v ∪ ⋃ t : τ, {ψ t.1 0} = B.vertexGraph T v :=
    union_eq_left.2 (iUnion_subset fun t => singleton_subset_iff.2 (hcentre t))
  rw [hmid, empty_union] at h1
  rw [hend] at h2
  exact polyhedronCollapses_trans h1 h2

end BlockDecomposition

end HandleCalculus.Shadow
