/-
The union of the pieces of a shadow in the four-cells.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.EdgeChart
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.FlowValence
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.LeafChart
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.VertexPiece

/-!
# The union of the pieces

Pieces in the four-cells of a block decomposition that end in the same trees make up a polyhedron
that has a model chart at each of its points and onto which the union of the cells collapses.

## Main definitions and results

* `HandleCalculus.Shadow.BlockDecomposition.pieceUnion`: the union.
* `HandleCalculus.Shadow.BlockDecomposition.exists_isLocalModel_pieceUnion`: the model charts.
* `HandleCalculus.Shadow.BlockDecomposition.polyhedronCollapses_pieceUnion`: the collapse.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Function Filter Topology Geometry Geometry.SimplicialComplex SpineModel
open Canon (IsPiecewiseAffineOn)
open Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W N : Set E}

namespace BlockDecomposition

variable (B : BlockDecomposition W N)

/-- The vertices of the simplices. -/
abbrev Vertices : Type _ :=
  {v : E // ({v} : Finset E) ∈ B.simplices}

/-- The union of sets given in the four-cells. -/
def pieceUnion (Z : E → Set E) : Set E :=
  ⋃ v : B.Vertices, Z v

instance finite_vertices : Finite B.Vertices :=
  Finite.of_injective (fun v : B.Vertices => (⟨{v.1}, v.2⟩ : ↥B.simplices)) fun _ _ h =>
    Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h :))

instance nonempty_vertices : Nonempty B.Vertices :=
  let ⟨s, hs⟩ := B.simplices_nonempty
  let ⟨v, hv⟩ := B.nonempty_of_mem s hs
  ⟨⟨v, B.down_closed s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩⟩

/-- A cell lies in the four-cells at its vertices. -/
theorem cell_subset_vertex {s : Finset E} (hs : s ∈ B.simplices) {v : E} (hv : v ∈ s) :
    B.cell s ⊆ B.cell {v} :=
  B.cell_subset_of_subset (B.down_closed s hs _ (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)) hs (Finset.singleton_subset_iff.2 hv)

/-- `N` is the union of the four-cells. -/
theorem iUnion_vertex_cell : ⋃ v : B.Vertices, B.cell {v.1} = N := by
  refine subset_antisymm (iUnion_subset fun v => ?_) ?_
  · exact (subset_biUnion_of_mem (u := B.cell) v.2).trans B.iUnion_cell.le
  · refine B.iUnion_cell.symm.le.trans (iUnion₂_subset fun s hs => ?_)
    obtain ⟨v, hv⟩ := B.nonempty_of_mem s hs
    exact subset_iUnion_of_subset ⟨v, B.down_closed s hs _ (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)⟩ (B.cell_subset_vertex hs hv)

/-- A four-cell lies in `W`. -/
theorem vertex_cell_subset {v : E} (hv : ({v} : Finset E) ∈ B.simplices) : B.cell {v} ⊆ W :=
  ((subset_biUnion_of_mem (u := B.cell) hv).trans B.iUnion_cell.le).trans B.subset

/-- Two four-cells meet in the cell of the edge between them. -/
theorem exists_edge_of_mem {u v : E} (hu : ({u} : Finset E) ∈ B.simplices)
    (hv : ({v} : Finset E) ∈ B.simplices) (huv : u ≠ v) {x : E} (hxu : x ∈ B.cell {u})
    (hxv : x ∈ B.cell {v}) : ∃ e : B.EdgesAt v, u ∈ (e : Finset E) ∧ x ∈ B.cell e := by
  classical
  by_cases h : ({u} : Finset E) ∪ {v} ∈ B.simplices
  · exact ⟨⟨_, h, by rw [Finset.card_union_of_disjoint (by simpa using huv)]; rfl,
      Finset.mem_union_right _ (Finset.mem_singleton_self v)⟩,
      Finset.mem_union_left _ (Finset.mem_singleton_self u),
      (B.cell_inter _ hu _ hv h).subset ⟨hxu, hxv⟩⟩
  · exact absurd hxv (disjoint_left.1 (B.disjoint_cell _ hu _ hv h) hxu)

variable {B} {φ : E → (Fin 4 → ℝ) → E} {T : Finset E → Set E} {Z : E → Set E}
  (hZ : ∀ v, ({v} : Finset E) ∈ B.simplices → B.IsVertexPiece T (φ v) v (Z v))

include hZ

/-- In a four-cell the union is the piece there. -/
theorem pieceUnion_inter_vertex {v : E} (hv : ({v} : Finset E) ∈ B.simplices) :
    B.pieceUnion Z ∩ B.cell {v} = Z v := by
  refine subset_antisymm ?_ fun x hx => ⟨mem_iUnion.2 ⟨⟨v, hv⟩, hx⟩, (hZ v hv).subset hx⟩
  rintro x ⟨hx, hxv⟩
  obtain ⟨⟨u, hu⟩, hxu⟩ := mem_iUnion.1 hx
  by_cases huv : u = v
  · exact huv ▸ hxu
  obtain ⟨e, hue, hxe⟩ := B.exists_edge_of_mem hu hv huv ((hZ u hu).subset hxu) hxv
  have h1 : x ∈ T e :=
    ((hZ u hu).inter_cell ⟨e, e.2.1, e.2.2.1, hue⟩).subset ⟨hxu, hxe⟩
  exact (((hZ v hv).inter_cell e).symm.subset h1).1

/-- In a three-cell the union is the tree. -/
theorem pieceUnion_inter_edge {e : Finset E} (he : e ∈ B.simplices) (hc : e.card = 2) :
    B.pieceUnion Z ∩ B.cell e = T e := by
  obtain ⟨v, hv⟩ := B.nonempty_of_mem e he
  have hvs := B.down_closed e he _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  rw [← (hZ v hvs).inter_cell ⟨e, he, hc, hv⟩, ← pieceUnion_inter_vertex hZ hvs, inter_assoc,
    inter_eq_right.2 (B.cell_subset_vertex he hv)]

/-- The union is a compact polyhedron. -/
theorem isCompactPolyhedron_pieceUnion [FiniteDimensional ℝ E] :
    IsCompactPolyhedron (B.pieceUnion Z) :=
  isCompactPolyhedron_iUnion fun v : B.Vertices => (hZ v.1 v.2).compact

/-- The union has a point. -/
theorem nonempty_pieceUnion : (B.pieceUnion Z).Nonempty :=
  let ⟨v⟩ := B.nonempty_vertices
  (hZ v.1 v.2).nonempty.mono (subset_iUnion (fun v : B.Vertices => Z v) v)

/-- The union lies in `N`. -/
theorem pieceUnion_subset : B.pieceUnion Z ⊆ N :=
  (iUnion_mono fun v : B.Vertices => (hZ v.1 v.2).subset).trans B.iUnion_vertex_cell.le

/-- The union is a product along all collars at one depth. -/
theorem exists_collar_pieceUnion
    (hφ : ∀ v, ({v} : Finset E) ∈ B.simplices → φ v '' Icc (-1) 1 = B.cell {v}) :
    ∃ d > 0, ∀ v, ({v} : Finset E) ∈ B.simplices → ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ v p ∈ B.pieceUnion Z ↔ φ v (Fin.snoc (Fin.init p) 1) ∈ B.pieceUnion Z) := by
  obtain ⟨d, hd, hall⟩ : ∃ d > 0, ∀ v : B.Vertices, ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ v p ∈ Z v ↔ φ v (Fin.snoc (Fin.init p) 1) ∈ Z v) := by
    have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ v : B.Vertices, ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
        (φ v p ∈ Z v ↔ φ v (Fin.snoc (Fin.init p) 1) ∈ Z v) :=
      eventually_all.2 fun v => by
        obtain ⟨d, hd, h⟩ := (hZ v.1 v.2).exists_collar
        filter_upwards [Ioc_mem_nhdsGT hd] with d' hd' p hp h3
        exact h p hp (by linarith [hd'.2])
    obtain ⟨d, h', hd⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨d, hd, h'⟩
  refine ⟨d, hd, fun v hv p hp h3 => ?_⟩
  have key : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, φ v q ∈ B.pieceUnion Z ↔ φ v q ∈ Z v := fun q hq => by
    rw [← pieceUnion_inter_vertex hZ hv]
    exact ⟨fun h => ⟨h, hφ v hv ▸ mem_image_of_mem _ hq⟩, And.left⟩
  rw [key p hp, key _ (by simpa using snoc_init_mem_cube hp (h := 0) ⟨le_rfl, zero_le_two⟩)]
  exact hall ⟨v, hv⟩ p hp h3

variable [FiniteDimensional ℝ E] {ψ : Finset E → (Fin 2 → ℝ) → E}
  (hT : ∀ e ∈ B.simplices, e.card = 2 → B.IsEdgeTree ψ e (T e))
  (hψ : ∀ t ∈ B.simplices, t.card = 3 →
    IsPLEmbeddingOn (Icc (-1) 1) (ψ t) ∧ ψ t '' Icc (-1) 1 = B.cell t)

include hT hψ

/-- The union has a chart of a model in `M` at each of its points, `M` holding the three models
without boundary, those of the pieces, and the half disc unless the trees have flows. -/
theorem exists_isLocalModel_pieceUnion {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (hZM : ∀ v, ({v} : Finset E) ∈ B.simplices → ∀ x ∈ Z v, x ∉ B.vertexWall v →
      ∃ m ∈ M, IsLocalModel (Z v) (B.cell {v}) m x)
    (hhalf : halfDisc ∈ M ∨ ∀ e ∈ B.simplices, e.card = 2 → ∃ p 𝒜,
      IsFlow (T e) {x | ∃ t ∈ B.simplices, e ⊂ t ∧ ψ t 0 = x} p 𝒜)
    (hφ : ∀ v, ({v} : Finset E) ∈ B.simplices → IsPLEmbeddingOn (Icc (-1) 1) (φ v) ∧
      φ v '' Icc (-1) 1 = B.cell {v} ∧
      ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ v '' openTop)
    (hψn : ∀ t ∈ B.simplices, t.card = 3 → (⋃ x ∈ t, B.cell {x}) ∈ 𝓝[W] (ψ t 0))
    {x : E} (hx : x ∈ B.pieceUnion Z) :
    ∃ m ∈ M, IsLocalModel (B.pieceUnion Z) W m x := by
  classical
  obtain ⟨d, hd, hX⟩ := exists_collar_pieceUnion hZ fun v hv => (hφ v hv).2.1
  obtain ⟨⟨v, hv⟩, hxv⟩ := mem_iUnion.1 hx
  by_cases hwall : x ∈ B.vertexWall v
  swap
  · obtain ⟨hn, -⟩ := (hZ v hv).exists_isLocalModel x hxv hwall
    obtain ⟨m, hm, hmodel⟩ := hZM v hv x hxv hwall
    refine ⟨m, hm, hmodel.enlarge (B.vertex_cell_subset hv) hn fun y hy => ?_⟩
    rw [← pieceUnion_inter_vertex hZ hv]
    exact ⟨fun h => ⟨h, hy⟩, And.left⟩
  obtain ⟨e, hxe⟩ := mem_iUnion.1 hwall
  have hTe := hT e e.2.1 e.2.2.1
  have hxT : x ∈ T e := (pieceUnion_inter_edge hZ e.2.1 e.2.2.1).subset ⟨hx, hxe⟩
  by_cases hcentre : ∃ t ∈ B.simplices, (e : Finset E) ⊂ t ∧ ψ t 0 = x
  · obtain ⟨t, ht, het, rfl⟩ := hcentre
    have htc : t.card = 3 := by
      have := Finset.card_lt_card het
      have := B.card_le t ht
      have := e.2.2.1
      omega
    have hcol : ∀ f : Finset E, f ⊆ t → f.card = 2 → ∃ κ : (Fin 2 → ℝ) × ℝ → E,
        IsPiecewiseAffineOn κ columnBox ∧ InjOn κ columnBox ∧ MapsTo κ columnBox (B.cell f) ∧
        (∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ (z, 0) = ψ t z) ∧
        (∀ p ∈ columnBox, 0 < p.2 → κ p ∉ B.cell t) ∧
        ∀ p ∈ columnBox, κ p ∈ B.pieceUnion Z ↔ p.1 = 0 := fun f hft hfc => by
      have hf := B.down_closed t ht f hft (Finset.card_pos.1 (by omega))
      obtain ⟨κ, h1, h2, h3, h4, h5, h6⟩ :=
        (hT f hf hfc).exists_column t ht (ssubset_of_card hft hfc htc)
      refine ⟨κ, h1, h2, h3, h4, h5, fun p hp => ?_⟩
      rw [← h6 p hp, ← pieceUnion_inter_edge hZ hf hfc]
      exact ⟨fun h => ⟨h, h3 hp⟩, And.left⟩
    choose! κ hκ using hcol
    exact ⟨disc, hM (by simp [closedModels]), B.isLocalModel_leaf hφ hd hX ht htc (hψ t ht htc).1.1
      (fun f hft hfc => hκ f hft hfc) (hψn t ht htc)⟩
  · push Not at hcentre
    obtain ⟨χ, hχ, himg, hint⟩ := hTe.exists_chart
    obtain ⟨q, hq, rfl, hn⟩ := hint x hxT hcentre
    set χi := invFunOn χ (Icc (-1) 1)
    have hleft : LeftInvOn χi χ (Icc (-1) 1) := hχ.1.leftInvOn_invFunOn
    have hTsub : T e ⊆ χ '' Icc (-1) 1 := himg ▸ hTe.subset
    have hinj : InjOn χi (T e) := fun y hy z hz h => by
      obtain ⟨a, ha, rfl⟩ := hTsub hy
      obtain ⟨b, hb, rfl⟩ := hTsub hz
      rw [hleft ha, hleft hb] at h
      rw [h]
    have hgraph := hTe.graph.image ((isPiecewiseAffineOn_invFunOn (isCompactPolyhedron_cube 3)
      (isPiecewiseAffineOn_of_isPLEmbeddingOn hχ) hχ.1).mono hTsub) hinj
    have hqC : q ∈ Icc (-1 : Fin 3 → ℝ) 1 :=
      ⟨fun i => (abs_lt.1 (hq i)).1.le, fun i => (abs_lt.1 (hq i)).2.le⟩
    obtain ⟨D, hD, hne, h3, -⟩ := hgraph.2.2 q ⟨χ q, hxT, hleft hqC⟩
    have hΓ : ∀ p ∈ Icc (-1 : Fin 3 → ℝ) 1, χ p ∈ B.pieceUnion Z ↔ p ∈ χi '' T e := fun p hp => by
      rw [← pieceUnion_inter_edge hZ e.2.1 e.2.2.1]
      constructor
      · exact fun h => ⟨χ p, ⟨h, himg ▸ mem_image_of_mem χ hp⟩, hleft hp⟩
      · rintro ⟨y, ⟨hy, hye⟩, hyp⟩
        obtain ⟨a, ha, rfl⟩ := himg.symm.subset hye
        rw [hleft ha] at hyp
        exact hyp ▸ hy
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 e.2.2.1
    have hn' : B.cell {a} ∪ B.cell {b} ∈ 𝓝[W] (χ q) := by
      rwa [he, Finset.set_biUnion_insert, Finset.set_biUnion_singleton] at hn
    obtain ⟨m, hm, hmodel⟩ := B.exists_isLocalModel_edge hφ hd hX hab (he ▸ e.2.1) hχ
      (he ▸ himg.le) hΓ hq hD hne h3 hn'
    refine ⟨m, ?_, hmodel⟩
    rcases hm with rfl | ⟨rfl, hcard⟩ | rfl
    · exact hM (by simp [closedModels])
    · refine hhalf.resolve_right fun hflow => ?_
      obtain ⟨p, 𝒜, h𝒜⟩ := hflow e e.2.1 e.2.2.1
      have hleftT : LeftInvOn χ χi (T e) := fun y hy => by
        obtain ⟨c, hc, rfl⟩ := hTsub hy
        rw [hleft hc]
      have hχi : ContinuousOn χi (T e) := ((isPiecewiseAffineOn_invFunOn (isCompactPolyhedron_cube 3)
        (isPiecewiseAffineOn_of_isPLEmbeddingOn hχ) hχ.1).mono hTsub).1
      have := (h𝒜.image hTe.graph.2.1 hχi hleftT).two_le_card ⟨χ q, hxT, hleft hqC⟩
        (by
          rintro ⟨y, ⟨t, ht, het, rfl⟩, hy⟩
          refine hcentre t ht het ?_
          rw [← hleftT (hTe.graph.2.1 ⟨t, ht, het, rfl⟩), hy]) hD
      omega
    · exact hM (by simp [closedModels])

/-- The union of the cells collapses onto the union of the pieces. -/
theorem polyhedronCollapses_pieceUnion : PolyhedronCollapses N (B.pieceUnion Z) := by
  classical
  let ε := {e : Finset E // e ∈ B.simplices ∧ e.card = 2}
  let τ := {t : Finset E // t ∈ B.simplices ∧ t.card = 3}
  have : Finite ε := Finite.of_injective (fun e : ε => (⟨e.1, e.2.1⟩ : ↥B.simplices))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
  have : Finite τ := Finite.of_injective (fun t : τ => (⟨t.1, t.2.1⟩ : ↥B.simplices))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
  have hA := isCompactPolyhedron_pieceUnion hZ
  have h1 := polyhedronCollapses_iUnion (ι := B.Vertices)
    (fun v => (hZ v.1 v.2).collapses) (A := ∅)
    (by simpa using isCompactPolyhedron_finset (∅ : Finset E)) (by simp) (by
      intro v u hvu x hx
      obtain ⟨e, -, hxe⟩ :=
        B.exists_edge_of_mem u.2 v.2 (fun h => hvu (Subtype.ext h.symm)) hx.2 hx.1
      exact Or.inr (mem_iUnion.2 ⟨e, hxe⟩))
  have h2 := polyhedronCollapses_iUnion (ι := ε) (fun e => (hT e.1 e.2.1 e.2.2).collapses) hA
    (fun e x hx => Or.inl ((pieceUnion_inter_edge hZ e.2.1 e.2.2).subset ⟨hx.2, hx.1⟩)) (by
      intro e f hef x hx
      obtain ⟨t, ht, htc, het, -, hxt⟩ := B.exists_common_triangle e.2.1 f.2.1 e.2.2 f.2.2
        (fun h => hef (Subtype.ext h)) hx.1 hx.2
      exact Or.inr (mem_iUnion.2 ⟨⟨t, ht, ssubset_of_card het e.2.2 htc⟩, hxt⟩))
  have h3 := polyhedronCollapses_iUnion (ι := τ)
    (fun t => cell_collapses_centre hψ t.2.1 t.2.2) hA (by
      rintro t x ⟨hxt, hxX⟩
      obtain ⟨v, hv⟩ := B.nonempty_of_mem t.1 t.2.1
      obtain ⟨e, het⟩ := B.exists_edgeAt t.2.1 t.2.2 hv
      refine ((hT e e.2.1 e.2.2.1).inter_cell t.1 t.2.1 het).subset ⟨?_, hxt⟩
      exact (pieceUnion_inter_edge hZ e.2.1 e.2.2.1).subset
        ⟨hxX, B.cell_subset_of_subset e.2.1 t.2.1 het.subset hxt⟩) (by
      intro t s hts x hx
      exact absurd hx.2 (disjoint_left.1 (B.disjoint_triangles t.2.1 s.2.1 t.2.2 s.2.2
        fun h => hts (Subtype.ext h)) hx.1))
  have e1 : ∅ ∪ ⋃ v : B.Vertices, B.cell {v.1} = N := by rw [empty_union, B.iUnion_vertex_cell]
  have e2 : ∅ ∪ ⋃ v : B.Vertices, (Z v ∪ B.vertexWall v) =
      B.pieceUnion Z ∪ ⋃ e : ε, B.cell e.1 := by
    ext x
    simp only [empty_union, pieceUnion, vertexWall, mem_union, mem_iUnion]
    constructor
    · rintro ⟨v, h | ⟨e, h⟩⟩
      · exact Or.inl ⟨v, h⟩
      · exact Or.inr ⟨⟨e.1, e.2.1, e.2.2.1⟩, h⟩
    · rintro (⟨v, h⟩ | ⟨e, h⟩)
      · exact ⟨v, Or.inl h⟩
      · obtain ⟨v, hv⟩ := B.nonempty_of_mem e.1 e.2.1
        exact ⟨⟨v, B.down_closed _ e.2.1 _ (Finset.singleton_subset_iff.2 hv)
          (Finset.singleton_nonempty v)⟩, Or.inr ⟨⟨e.1, e.2.1, e.2.2, hv⟩, h⟩⟩
  have e3 : B.pieceUnion Z ∪ ⋃ e : ε,
      (T e.1 ∪ ⋃ t : {t // t ∈ B.simplices ∧ e.1 ⊂ t}, B.cell t) =
      B.pieceUnion Z ∪ ⋃ t : τ, B.cell t.1 := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨e, h | ⟨t, h⟩⟩)
      · exact Or.inl h
      · exact Or.inl ((pieceUnion_inter_edge hZ e.2.1 e.2.2).symm.subset h).1
      · have hlt := Finset.card_lt_card t.2.2
        have hle := B.card_le _ t.2.1
        have he2 := e.2.2
        exact Or.inr ⟨⟨t.1, t.2.1, by omega⟩, h⟩
    · rintro (h | ⟨t, h⟩)
      · exact Or.inl h
      · obtain ⟨v, hv⟩ := B.nonempty_of_mem t.1 t.2.1
        obtain ⟨e, het⟩ := B.exists_edgeAt t.2.1 t.2.2 hv
        exact Or.inr ⟨⟨e.1, e.2.1, e.2.2.1⟩, Or.inr ⟨⟨t.1, t.2.1, het⟩, h⟩⟩
  have e4 : B.pieceUnion Z ∪ ⋃ t : τ, {ψ t.1 0} = B.pieceUnion Z := by
    refine union_eq_left.2 (iUnion_subset fun t => singleton_subset_iff.2 ?_)
    obtain ⟨v, hv⟩ := B.nonempty_of_mem t.1 t.2.1
    obtain ⟨e, het⟩ := B.exists_edgeAt t.2.1 t.2.2 hv
    exact ((pieceUnion_inter_edge hZ e.2.1 e.2.2.1).symm.subset
      (((hT e e.2.1 e.2.2.1).inter_cell t.1 t.2.1 het).symm.subset (mem_singleton _)).1).1
  rw [e1, e2] at h1
  rw [e3] at h2
  rw [e4] at h3
  exact polyhedronCollapses_trans h1 (polyhedronCollapses_trans h2 h3)

end BlockDecomposition

end HandleCalculus.Shadow
