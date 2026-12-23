import Canon.Topology.CWComplex.Classical.TopologicalGraph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite

open Set CategoryTheory

namespace Topology.CWComplex.Sanity

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A discrete space (the CW complex with only 0-cells) is a graph; in particular a single vertex
and the empty space are graphs. Catches a definition requiring an edge or nonemptiness.
Catalogue: ht-def-graph. -/
instance isGraph_univ_of_discrete {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] :
    IsGraph (univ : Set Y) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact inferInstanceAs (IsEmpty PEmpty)⟩

/-- A graph is its own 1-skeleton (`skeletonLT C 2`, the closed cells of dimension `< 2`). Catches
an off-by-one dimension bound (no cells of dimension `≥ 3`). Catalogue: ht-def-graph. -/
theorem skeletonLT_two_eq_of_isGraph [T2Space X] [IsGraph C] : (skeletonLT C 2 : Set X) = C := by
  rw [RelCWComplex.coe_skeletonLT, empty_union]
  conv_rhs => rw [← CWComplex.union (C := C)]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, -, j, hj⟩
    exact ⟨m, j, hj⟩
  · rintro ⟨m, j, hj⟩
    refine ⟨m, ?_, j, hj⟩
    by_contra h
    have h2 : 2 ≤ m := by exact_mod_cast not_lt.1 h
    exact (IsGraph.isEmpty_cell (C := C) m h2).false j

/-- For a Hausdorff graph the weak topology with respect to the vertices and closed edges is the
subspace topology of `C`. Catches coinducing from open cells, omitting the vertices, or taking the
supremum in the wrong direction. Catalogue: ht-def-weak-topology. -/
theorem weakTopology_eq_instTopologicalSpaceSubtype [T2Space X] [IsGraph C] :
    weakTopology C = instTopologicalSpaceSubtype := by
  have hcont : ∀ n (j : cell C n),
      Continuous[_, weakTopology C] (inclusion (closedCell_subset_complex n j)) := by
    intro n j
    rw [continuous_iff_coinduced_le]
    match n, j with
    | 0, v => exact le_sup_of_le_left (le_iSup_of_le v le_rfl)
    | 1, e => exact le_sup_of_le_right (le_iSup_of_le e le_rfl)
    | n + 2, j => exact ((IsGraph.isEmpty_cell (C := C) (n + 2) (by omega)).false j).elim
  refine le_antisymm (sup_le (iSup_le fun v ↦ ?_) (iSup_le fun e ↦ ?_)) ?_
  · exact continuous_iff_coinduced_le.1 (continuous_inclusion _)
  · exact continuous_iff_coinduced_le.1 (continuous_inclusion _)
  refine continuous_id_iff_le.1 ((@continuous_iff_isClosed _ _ instTopologicalSpaceSubtype
    (weakTopology C) id).2 fun s hs ↦ ?_)
  have hX : IsClosed ((↑) '' s : Set X) := by
    rw [CWComplex.closed C _ (by rintro _ ⟨x, -, rfl⟩; exact x.2)]
    intro n j
    have h1 : IsClosed (inclusion (closedCell_subset_complex n j) ⁻¹' s) := by
      let _ : TopologicalSpace C := weakTopology C
      exact hs.preimage (hcont n j)
    convert (RelCWComplex.isClosed_closedCell (C := C) (i := j)).isClosedMap_subtype_val _ h1
      using 1
    ext x
    constructor
    · rintro ⟨⟨x', hx', rfl⟩, hy⟩
      exact ⟨⟨_, hy⟩, hx', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨_, hy, rfl⟩, y.2⟩
  exact isClosed_induced_iff.2 ⟨_, hX, Subtype.val_injective.preimage_image s⟩

/-- A graph with no edges (a discrete space) has the discrete weak topology. Catches dropping the
vertex summand, on which isolated vertices depend. Catalogue: ht-def-weak-topology. -/
theorem weakTopology_univ_of_discrete {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] :
    weakTopology (univ : Set Y) = ⊥ := by
  rw [weakTopology_eq_instTopologicalSpaceSubtype]
  exact DiscreteTopology.eq_bot

/-- A subgraph of a graph is a graph (with its induced CW structure). Catches a subgraph notion
whose cells are not cells of `C`. Catalogue: ht-def-subgraph. -/
theorem isGraph_subcomplex [T2Space X] [IsGraph C] (T : Subcomplex C) : IsGraph (T : Set X) :=
  ⟨fun n hn ↦ ⟨fun i ↦ (IsGraph.isEmpty_cell (C := C) n hn).false i.1⟩⟩

/-- A subgraph is a closed subspace (Hatcher's second description). Catches a carrier that is an
arbitrary union of open cells. Catalogue: ht-def-subgraph. -/
theorem isClosed_subcomplex [T2Space X] (T : Subcomplex C) : IsClosed (T : Set X) :=
  RelCWComplex.isClosed (C := (T : Set X)) (D := ∅)

/-- A single vertex is a tree. Catches a tree notion requiring an edge. Catalogue:
ht-def-tree-graph-theory. -/
theorem isTree_unit : IsTree (univ : Set Unit) :=
  ⟨inferInstance, inferInstance⟩

/-- The empty graph is not a tree. Catches "a graph with no cycles" (the empty graph has none).
Catalogue: ht-def-tree-graph-theory. -/
theorem not_isTree_empty : ¬ IsTree (univ : Set Empty) := by
  rintro ⟨-, h⟩
  obtain ⟨⟨x, -⟩⟩ := (inferInstance : Nonempty (univ : Set Empty))
  exact x.elim

/-- Two vertices and no edges form a graph that is not a tree. Catches dropping connectedness
(a forest is not a tree). Catalogue: ht-def-tree-graph-theory. -/
theorem not_isTree_bool : ¬ IsTree (univ : Set Bool) := by
  rintro ⟨-, h⟩
  have := (isPreconnected_univ (α := (univ : Set Bool))).subsingleton
    (mem_univ ⟨true, trivial⟩) (mem_univ ⟨false, trivial⟩)
  exact absurd (congrArg Subtype.val this) (by decide)

/-- A tree in a graph is exactly a subgraph that is a tree in its own right. Catches a subcomplex
notion of tree that disagrees with `IsTree`. Catalogue: ht-def-tree-graph-theory. -/
theorem subcomplex_isTree_iff [T2Space X] [IsGraph C] (T : Subcomplex C) :
    T.IsTree ↔ IsTree (T : Set X) :=
  ⟨fun h ↦ ⟨isGraph_subcomplex T, h⟩, fun h ↦ h.2⟩

/-- The empty subgraph is not a tree. Catches a tree notion without nonemptiness. Catalogue:
ht-def-tree-graph-theory. -/
theorem not_isTree_skeletonLT_zero [T2Space X] [IsGraph C] : ¬ (skeletonLT C 0).IsTree := by
  intro h
  have : ContractibleSpace ((skeletonLT C 0 : Subcomplex C) : Set X) := h
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty ((skeletonLT C 0 : Subcomplex C) : Set X))
  rw [CWComplex.skeletonLT_zero_eq_empty] at hx
  exact hx

/-- A maximal tree contains every vertex point of `C`. Catches a maximal-tree notion without the
all-vertices condition. Catalogue: ht-def-maximal-tree. -/
theorem closedCell_zero_subset_of_isMaximalTree [T2Space X] [IsGraph C] {T : Subcomplex C}
    (hT : T.IsMaximalTree) (v : cell C 0) : closedCell 0 v ⊆ (T : Set X) :=
  RelCWComplex.Subcomplex.closedCell_subset_of_mem T (by rw [hT.I_zero]; trivial)

/-- Two vertices and no edges: no subgraph is a maximal tree, although `{true}` is maximal among
trees under inclusion. Catches ⸢maximal under inclusion⸣ in place of ⸢contains every vertex⸣.
Catalogue: ht-def-maximal-tree. -/
theorem not_isMaximalTree_bool (T : Subcomplex (univ : Set Bool)) : ¬ T.IsMaximalTree := by
  intro hT
  have : ContractibleSpace (T : Set Bool) := hT.isTree
  have hv (b : Bool) : b ∈ (T : Set Bool) :=
    closedCell_zero_subset_of_isMaximalTree hT ⟨b, trivial⟩
      (by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl)
  have := (isPreconnected_univ (α := (T : Set Bool))).subsingleton
    (mem_univ ⟨true, hv true⟩) (mem_univ ⟨false, hv false⟩)
  simp at this

/-- In a graph with one vertex, the 0-skeleton (the vertex alone) is a maximal tree: Hatcher's
example with every cycle edge deleted. Catches a maximal-tree notion that admits nothing.
Catalogue: ht-def-maximal-tree. -/
theorem isMaximalTree_skeletonLT_one [T2Space X] [IsGraph C] (h0 : Nat.card (cell C 0) = 1) :
    (skeletonLT C 1).IsMaximalTree := by
  obtain ⟨_, ⟨v⟩⟩ := Nat.card_eq_one_iff_unique.1 h0
  refine ⟨?_, ?_⟩
  · show ContractibleSpace ((skeletonLT C 1 : Subcomplex C) : Set X)
    have hs : ((skeletonLT C 1 : Subcomplex C) : Set X) = {map 0 v ![]} := by
      rw [RelCWComplex.coe_skeletonLT, empty_union]
      ext x
      simp only [mem_iUnion, mem_singleton_iff]
      constructor
      · rintro ⟨m, hm, j, hj⟩
        obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
        rw [RelCWComplex.closedCell_zero_eq_singleton, Subsingleton.elim j v] at hj
        exact hj
      · rintro rfl
        exact ⟨0, by norm_num, v, by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl⟩
    rw [hs]
    infer_instance
  · ext v
    simp only [RelCWComplex.skeletonLT_I, Nat.cast_zero, Order.lt_one_iff, ofPred_true, mem_univ]

section Edgepath

variable {x y z : X}

/-- The constant path traverses no edge. Catches a traversal notion that drops monotonicity or the
image condition. Catalogue: ht-def-edge-path-graph-theory. -/
theorem not_traversesEdge_refl (e : cell C 1) (up : Bool) :
    ¬ TraversesEdge (Path.refl x) e up := by
  rintro ⟨-, h⟩
  have h1 : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ∈ Ioo 0 1 :=
    ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩
  have h2 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Ioo 0 1 :=
    ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩
  have h12 : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) <
      ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.mk_lt_mk.2 (by norm_num)
  cases up
  · rw [if_neg Bool.false_ne_true] at h
    have := h h1 h2 h12
    exact lt_irrefl _ this
  · rw [if_pos rfl] at h
    have := h h1 h2 h12
    exact lt_irrefl _ this

/-- For `t ∈ (0, 1)`, the edge coordinate `2t - 1` lies in the open ball. -/
private lemma two_mul_sub_one_mem_ball {t : unitInterval} (ht : t ∈ Ioo 0 1) :
    (fun _ ↦ 2 * (t : ℝ) - 1 : Fin 1 → ℝ) ∈ Metric.ball 0 1 := by
  obtain ⟨h0, h1⟩ := ht
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  intro _
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- The standard traversal of an edge traverses it upwards. Catches a traversal notion that admits
no path. Catalogue: ht-def-edge-path-graph-theory. -/
theorem traversesEdge_edgeTraversal (e : cell C 1) : TraversesEdge (edgeTraversal e) e true := by
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, two_mul_sub_one_mem_ball ht, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hy
      have hy0 := hy 0
      rw [Real.norm_eq_abs, abs_lt] at hy0
      refine ⟨⟨(y 0 + 1) / 2, ⟨by linarith, by linarith⟩⟩, ⟨?_, ?_⟩, ?_⟩
      · change (0 : ℝ) < (y 0 + 1) / 2; linarith
      · change (y 0 + 1) / 2 < (1 : ℝ); linarith
      · change map 1 e (fun _ ↦ 2 * ((y 0 + 1) / 2) - 1) = map 1 e y
        congr 1
        funext i
        rw [Subsingleton.elim i 0]
        ring
  · rw [if_pos rfl]
    intro s hs t ht hst
    change (map 1 e).symm (map 1 e fun _ ↦ 2 * (s : ℝ) - 1) 0 <
      (map 1 e).symm (map 1 e fun _ ↦ 2 * (t : ℝ) - 1) 0
    rw [(map 1 e).left_inv (by rw [source_eq]; exact two_mul_sub_one_mem_ball hs),
      (map 1 e).left_inv (by rw [source_eq]; exact two_mul_sub_one_mem_ball ht)]
    have : (s : ℝ) < t := hst
    linarith

/-- The reversed standard traversal of an edge traverses it downwards. Catches a traversal notion
whose downward orientation admits no path. Catalogue: ht-def-edge-path-graph-theory. -/
theorem traversesEdge_edgeTraversal_symm (e : cell C 1) :
    TraversesEdge (edgeTraversal e).symm e false := by
  have hσ (t : unitInterval) (ht : t ∈ Ioo 0 1) : unitInterval.symm t ∈ Ioo 0 1 := by
    obtain ⟨h0, h1⟩ := ht
    have h0' : (0 : ℝ) < t := h0
    have h1' : (t : ℝ) < 1 := h1
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) < 1 - (t : ℝ); linarith
    · change 1 - (t : ℝ) < 1; linarith
  refine ⟨?_, ?_⟩
  · rw [← (traversesEdge_edgeTraversal e).1]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hσ t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, hσ t ht, ?_⟩
      change edgeTraversal e (unitInterval.symm (unitInterval.symm t)) = _
      rw [unitInterval.symm_symm]
  · rw [if_neg Bool.false_ne_true]
    intro s hs t ht hst
    change (map 1 e).symm (map 1 e fun _ ↦ 2 * (unitInterval.symm t : ℝ) - 1) 0 <
      (map 1 e).symm (map 1 e fun _ ↦ 2 * (unitInterval.symm s : ℝ) - 1) 0
    rw [(map 1 e).left_inv (by rw [source_eq]; exact two_mul_sub_one_mem_ball (hσ t ht)),
      (map 1 e).left_inv (by rw [source_eq]; exact two_mul_sub_one_mem_ball (hσ s hs))]
    have : (s : ℝ) < t := hst
    simp only [unitInterval.coe_symm_eq]
    linarith

/-- The path of a two-step edgepath is the concatenation `δ.trans δ'` of the paths along its two
edges. Catches the reversed composition order.
Catalogue: ht-def-edge-path-graph-theory. -/
theorem toPath_cons_cons_nil (δ : Path x y) (δ' : Path y z) (e e' : cell C 1) (u u' : Bool)
    (h : TraversesEdge δ e u) (h' : TraversesEdge δ' e' u')
    (hz : z ∈ ⋃ v : cell C 0, closedCell 0 v) :
    (Edgepath.cons δ e u h (.cons δ' e' u' h' (.nil z hz))).toPath = δ.trans δ' := by
  simp only [Edgepath.toPath]

/-- Crossing an edge and immediately crossing it back is backtracking (Hatcher).
Catalogue: ht-def-edge-path-graph-theory. -/
theorem not_isNonbacktracking_cons_cons_not (δ : Path x y) (δ' : Path y z) (e : cell C 1)
    (u : Bool) (h : TraversesEdge δ e u) (h' : TraversesEdge δ' e (!u)) (p : Edgepath C z z) :
    ¬ (Edgepath.cons δ e u h (.cons δ' e (!u) h' p)).IsNonbacktracking := by
  cases u <;> simp [Edgepath.IsNonbacktracking, Edgepath.steps]

/-- Crossing the same edge twice in the same direction (e.g. going twice round a loop edge) is
not backtracking. Catches a nonbacktracking condition that ignores orientation.
Catalogue: ht-def-edge-path-graph-theory. -/
theorem isNonbacktracking_cons_cons_same (δ : Path x y) (δ' : Path y z) (e : cell C 1)
    (u : Bool) (h : TraversesEdge δ e u) (h' : TraversesEdge δ' e u)
    (hz : z ∈ ⋃ v : cell C 0, closedCell 0 v) :
    (Edgepath.cons δ e u h (.cons δ' e u h' (.nil z hz))).IsNonbacktracking := by
  simp [Edgepath.IsNonbacktracking, Edgepath.steps]

end Edgepath

/-- The standard traversal of an edge passes through the centre `Φₑ(0)` at time `1/2`. Catches a
non-affine or half-speed parametrisation. Catalogue:
ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
theorem edgeTraversal_half (e : cell C 1) :
    edgeTraversal e ⟨1 / 2, by norm_num, by norm_num⟩ = map 1 e 0 := by
  change map 1 e (fun _ ↦ 2 * (1 / 2 : ℝ) - 1) = map 1 e 0
  congr 1
  funext
  norm_num

omit [TopologicalSpace X] [CWComplex C] in
/-- Groupoid bookkeeping for `edgeLoop_comp_edgeLoop_false`. -/
private lemma comp_inv_aux {G : Type*} [Groupoid G] {x a b : G} (A : x ⟶ a) (E : a ⟶ b)
    (B : b ⟶ x) (A' : a ⟶ x) (E' : b ⟶ a) (B' : x ⟶ b) (hA : A' = Groupoid.inv A)
    (hE : E' = Groupoid.inv E) (hB : B' = Groupoid.inv B) :
    (A ≫ E ≫ B) ≫ B' ≫ E' ≫ A' = 𝟙 x := by
  subst hA hE hB
  simp [Groupoid.inv_eq_inv]

/-- Reversing the orientation of the edge inverts the loop `fα` in `π₁(C, x₀)`. Catches a wrong
orientation convention (e.g. the `false` branch not reversing the edge, or returning along the
wrong tree path). Catalogue: ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
theorem edgeLoop_comp_edgeLoop_false [T2Space X] [IsGraph C] {T : Subcomplex C}
    (hT : T.IsMaximalTree) {x₀ : X} (hx₀ : x₀ ∈ T) (e : cell C 1) :
    edgeLoop hT hx₀ e true ≫ edgeLoop hT hx₀ e false = 𝟙 _ := by
  have : ContractibleSpace (T : Set X) := hT.isTree
  simp only [edgeLoop, cond_true, cond_false, Path.Homotopic.Quotient.mk_trans]
  refine comp_inv_aux (G := FundamentalGroupoid C) _ _ _ _ _ _ ?_ rfl ?_ <;>
    exact Quotient.sound (by
      rw [Path.map_symm]
      exact (SimplyConnectedSpace.paths_homotopic _ _).map
        ⟨_, continuous_inclusion T.subset_complex⟩)

/-- For an edge `e` of the maximal tree itself, the loop `fα` is the identity of `π₁(C, x₀)`, in
either direction (the degenerate case decided by extending `edgeLoop` to all edges). Catches a
loop that leaves `T` or crosses `e` more than once. Catalogue:
ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
theorem edgeLoop_of_mem [T2Space X] [IsGraph C] {T : Subcomplex C} (hT : T.IsMaximalTree)
    {x₀ : X} (hx₀ : x₀ ∈ T) (e : cell C 1) (he : e ∈ T.I 1) (up : Bool) :
    edgeLoop hT hx₀ e up = 𝟙 _ := by
  have : ContractibleSpace (T : Set X) := hT.isTree
  have key : ∀ γ : Path (⟨x₀, T.subset_complex hx₀⟩ : C) ⟨x₀, T.subset_complex hx₀⟩,
      range γ ⊆ {x : C | (x : X) ∈ T} →
        FundamentalGroupoid.fromPath (.mk γ) = 𝟙 (FundamentalGroupoid.mk _) := by
    intro γ hγ
    let γT : Path (⟨x₀, hx₀⟩ : (T : Set X)) ⟨x₀, hx₀⟩ :=
      { toFun t := ⟨γ t, hγ ⟨t, rfl⟩⟩
        continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
        source' := by ext; simp only [γ.source]
        target' := by ext; simp only [γ.target] }
    have hγT : γ = γT.map (continuous_inclusion T.subset_complex) := by ext; rfl
    rw [FundamentalGroupoid.id_eq_path_refl, hγT]
    exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic γT (Path.refl _)).map
      ⟨_, continuous_inclusion T.subset_complex⟩)
  have hcl : closedCell 1 e ⊆ T := RelCWComplex.Subcomplex.closedCell_subset_of_mem T he
  have hed (t : unitInterval) : edgeTraversal e t ∈ (T : Set X) := hcl ⟨_, by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun _ ↦ abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩
  have hmap : ∀ {a b : X} (ha : a ∈ T) (hb : b ∈ T) (p : Path (⟨a, ha⟩ : (T : Set X)) ⟨b, hb⟩),
      range (p.map (continuous_inclusion T.subset_complex)) ⊆ {x : C | (x : X) ∈ T} := by
    rintro a b ha hb p _ ⟨t, rfl⟩
    exact (p t).2
  cases up <;>
  · simp only [edgeLoop, cond_true, cond_false]
    refine key _ ?_
    simp only [Path.trans_range, union_subset_iff]
    refine ⟨hmap _ _ _, ?_, hmap _ _ _⟩
    rintro _ ⟨t, rfl⟩
    exact hed _

/-- The base vertex has height `0`. Catches an off-by-one base convention. Catalogue:
ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem vertexHeight_base (v₀ : cell C 0) : vertexHeight v₀ (map 0 v₀ ![]) = 0 :=
  le_antisymm (sInf_le ⟨0, ⟨v₀, rfl, by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl⟩,
    Nat.cast_zero⟩) zero_le

/-- A vertex adjacent to, and different from, the base vertex has height `1`. Catches a height
that ignores adjacency or counts `heightLE` from `1`. Catalogue:
ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem vertexHeight_of_adj {v₀ v : cell C 0} (hadj : (OneSkeletonGraph C).Adj v₀ v)
    (hne : v ≠ v₀) : vertexHeight v₀ (map 0 v ![]) = 1 := by
  refine le_antisymm (sInf_le ⟨1, ⟨v, Or.inr ⟨v₀, rfl, hadj⟩, ?_⟩, Nat.cast_one⟩) ?_
  · rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl
  refine le_sInf ?_
  rintro _ ⟨n, ⟨w, hw, hx⟩, rfl⟩
  rcases n with _ | n
  · rw [RelCWComplex.closedCell_zero_eq_singleton] at hx
    exact (hne ((RelCWComplex.injective_map_zero C hx).trans hw)).elim
  · exact Nat.one_le_cast.2 (Nat.succ_pos n)

/-- A point of an open edge is no vertex, so its vertex height is `⊤`, strictly above the height
`0` of the base vertex. Catches a vertex height whose default value at a non-vertex is a genuine
height. Catalogue: ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem vertexHeight_eq_top_of_mem_openCell (v₀ : cell C 0) {e : cell C 1} {x : X}
    (hx : x ∈ openCell 1 e) : vertexHeight v₀ x = ⊤ := by
  refine sInf_eq_top.2 ?_
  rintro _ ⟨n, ⟨w, -, hw⟩, rfl⟩
  rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hw
  subst hw
  refine ((RelCWComplex.disjoint_openCell_of_ne (C := C) (i := w) (j := e) ?_).ne_of_mem
    (by rw [RelCWComplex.openCell_zero_eq_singleton]; rfl) hx rfl).elim
  exact fun h ↦ Nat.zero_ne_one (congrArg Sigma.fst h)

/-- The vertex height vanishes exactly at the base vertex. Catches a vertex height whose value
`0` does not tell the base vertex from other points. Catalogue:
ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem vertexHeight_eq_zero_iff (v₀ : cell C 0) (x : X) :
    vertexHeight v₀ x = 0 ↔ x = map 0 v₀ ![] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vertexHeight_base v₀⟩
  by_contra hne
  refine absurd h (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_sInf ?_)))
  rintro _ ⟨n, ⟨w, hw, hx⟩, rfl⟩
  rcases n with _ | n
  · rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hx
    exact (hne (hx.trans (congrArg (fun u ↦ map 0 u ![]) hw))).elim
  · exact Nat.one_le_cast.2 (Nat.succ_pos n)

/-- The height function of a tree vanishes at the base vertex. Catches a height normalised away
from `0` at `v₀`, or a vertex wrongly treated as a point of an open edge. Catalogue:
ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem height_base (hC : IsTree C) (v₀ : cell C 0) :
    height hC v₀ ⟨map 0 v₀ ![],
      closedCell_subset_complex 0 v₀ (by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl)⟩
      = 0 := by
  rw [height, dif_neg]
  · rw [vertexHeight_base, ENat.toNat_zero, Nat.cast_zero]
  rintro ⟨e, he⟩
  refine (RelCWComplex.disjoint_openCell_of_ne (C := C) (i := v₀) (j := e) ?_).ne_of_mem
    (by rw [RelCWComplex.openCell_zero_eq_singleton]; rfl) he rfl
  exact fun h ↦ absurd (congrArg Sigma.fst h) (by simp)

/-- On an edge from the base vertex `v₀ = Φₑ(-1)` to an adjacent vertex `v = Φₑ(1)`, the height at
`Φₑ(-1/2)` is `1/4`. Catches an interpolation with the endpoints swapped (which gives `3/4`).
Catalogue: ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem height_neg_half (hC : IsTree C) {v₀ v : cell C 0} (hadj : (OneSkeletonGraph C).Adj v₀ v)
    (hne : v ≠ v₀) (e : cell C 1) (hneg : map 1 e (-1) = map 0 v₀ ![])
    (hpos : map 1 e 1 = map 0 v ![]) :
    height hC v₀ ⟨map 1 e (fun _ ↦ -1 / 2), RelCWComplex.openCell_subset_complex 1 e
      ⟨_, by rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; norm_num, rfl⟩⟩ = 1 / 4 := by
  have hball : (fun _ ↦ -1 / 2 : Fin 1 → ℝ) ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; norm_num
  have hx : map 1 e (fun _ ↦ -1 / 2) ∈ openCell 1 e := ⟨_, hball, rfl⟩
  have hex : ∃ e' : cell C 1, map 1 e (fun _ ↦ -1 / 2) ∈ openCell 1 e' := ⟨e, hx⟩
  rw [height, dif_pos hex]
  have hce : hex.choose = e := by
    have := RelCWComplex.eq_of_not_disjoint_openCell (C := C) (n := 1) (j := hex.choose) (i := e)
      (not_disjoint_iff.2 ⟨_, hex.choose_spec, hx⟩)
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  simp only [hce]
  rw [(map 1 e).left_inv (by rw [source_eq]; exact hball), hneg, hpos, vertexHeight_base,
    vertexHeight_of_adj hadj hne]
  norm_num

/-- A graph together with a contraction of it is a tree, and the contraction is exactly the
defining datum. Catches a tree notion weakened to ⸢a connected graph⸣ (path-connected in place of
contractible), under which `hc` is not a valid field. Catalogue: ht-def-tree-graph-theory. -/
theorem isTree_mk_contractibleSpace (hG : IsGraph C) (hc : ContractibleSpace C) :
    (IsTree.mk hG hc).contractibleSpace = hc :=
  rfl

/-- A tree `T` in a graph containing every vertex is a maximal tree, with no further condition.
Catches a maximal-tree notion with an extra requirement (e.g. that `T` omit some edge, which
excludes a tree being its own maximal tree), under which `mk h h0` is not yet a maximal tree.
Catalogue: ht-def-maximal-tree. -/
theorem isMaximalTree_mk_I_zero [IsGraph C] {T : Subcomplex C} (h : T.IsTree)
    (h0 : T.I 0 = univ) : (RelCWComplex.Subcomplex.IsMaximalTree.mk h h0).I_zero = h0 :=
  rfl

namespace GraphModels

open Metric Real

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
noncomputable def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa using exp_arg_mul_I_circle (-y)

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (one vertex `1`, one edge). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : _root_.Finite Unit)
      | 1 => (inferInstance : _root_.Finite Unit)
      | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : _root_.Finite Bool)
      | 1 => (inferInstance : _root_.Finite Unit)
      | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j
        · rfl
        · norm_num [intervalVertex] at h
        · norm_num [intervalVertex] at h
        · rfl
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
        · refine ⟨0, zero_lt_one, (show intervalCell 0 from true), ![], mem_zero_closedBall, ?_⟩
          change intervalVertex true = x 0
          rw [h]
          norm_num [intervalVertex]
        · refine ⟨0, zero_lt_one, (show intervalCell 0 from false), ![], mem_zero_closedBall, ?_⟩
          change intervalVertex false = x 0
          rw [h]
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

end GraphModels

section

open GraphModels

attribute [local instance] circleCWComplex intervalCWComplex

/-- The circle `S¹ = e⁰ ∪ e¹` is a graph: one vertex `1`, one edge attached at both endpoints to
it, no cells of dimension `≥ 2` (Hatcher: one vertex and one loop edge give a circle).
Catalogue: ht-def-graph. -/
theorem circle_isGraph_prepWitness : IsGraph (univ : Set Circle) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

attribute [local instance] circle_isGraph_prepWitness

/-- The interval `[-1, 1]` is a graph: two vertices `±1` and one edge. Catalogue: ht-def-graph. -/
theorem interval_isGraph_prepWitness : IsGraph (Icc (-1 : ℝ) 1) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- The interval `[-1, 1] ⊆ ℝ`, a single edge joining the two distinct vertices `±1`, is a tree:
a contractible graph (Hatcher). Catalogue: ht-def-tree-graph-theory. -/
theorem interval_isTree_prepWitness : IsTree (Icc (-1 : ℝ) 1) :=
  ⟨interval_isGraph_prepWitness, (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩⟩

/-- In the circle `S¹ = e⁰ ∪ e¹` (a graph with a single cycle, its one edge), the vertex alone,
the 0-skeleton `skeletonLT 1`, is a maximal tree: the cycle with its edge deleted. Catalogue: ht-def-maximal-tree. -/
theorem circle_maximalTree_prepWitness :
    (_root_.Topology.RelCWComplex.skeletonLT (univ : Set Circle) 1).IsMaximalTree :=
  isMaximalTree_skeletonLT_one
    (show Nat.card (_root_.Topology.RelCWComplex.cell (univ : Set Circle) 0) = 1 from
      Nat.card_unique (α := Unit))

end

section

open GraphModels

attribute [local instance] intervalCWComplex

/-- In the interval `[-1, 1] = e⁰ ∪ e⁰ ∪ e¹`, the midpoint `0` of the edge has vertex height
greater than that of the base vertex `-1`: there is a CW complex in `ℝ` with a point of an open
edge whose vertex height is strictly greater than the base vertex's. Catches a vertex height whose
default value at a non-vertex is the base vertex's `0`. Catalogue:
ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
theorem exists_vertexHeight_gt_base :
    ∃ (C : Set ℝ) (_ : CWComplex C) (v₀ : cell C 0) (e : cell C 1) (x : ℝ),
      x ∈ openCell 1 e ∧ vertexHeight v₀ (map 0 v₀ ![]) < vertexHeight v₀ x := by
  have hx : (0 : ℝ) ∈ openCell (C := Icc (-1 : ℝ) 1) 1 (show intervalCell 1 from ()) := by
    change (0 : ℝ) ∈ intervalMap 1 (show intervalCell 1 from ()) '' Metric.ball 0 1
    exact (intervalMap_one_image _).symm.subset ⟨by norm_num, by norm_num⟩
  refine ⟨Icc (-1 : ℝ) 1, intervalCWComplex, (show intervalCell 0 from false), (), 0, hx, ?_⟩
  rw [vertexHeight_base, vertexHeight_eq_top_of_mem_openCell _ hx]
  exact ENat.top_pos

end

section

open GraphModels

attribute [local instance] circleCWComplex intervalCWComplex circle_isGraph_prepWitness
  interval_isGraph_prepWitness

/-- The one edge of the interval `[-1, 1] = e⁰ ∪ e⁰ ∪ e¹`. -/
def intervalEdge : cell (Icc (-1 : ℝ) 1) 1 := (show intervalCell 1 from ())

/-- The time `1/8` of the unit interval. -/
noncomputable def eighth : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩

/-- The endpoint `Φₑ(-1) = -1` of the edge of the interval is a vertex. -/
theorem intervalEdge_neg_one_mem :
    map 1 intervalEdge (-1) ∈ ⋃ v : cell (Icc (-1 : ℝ) 1) 0, closedCell 0 v :=
  mem_iUnion.2 ⟨(show intervalCell 0 from false), by
    rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
    change (-1 : Fin 1 → ℝ) 0 = intervalVertex false
    norm_num [intervalVertex]⟩

/-- The endpoint `Φₑ(1) = 1` of the edge of the interval is a vertex. -/
theorem intervalEdge_one_mem :
    map 1 intervalEdge 1 ∈ ⋃ v : cell (Icc (-1 : ℝ) 1) 0, closedCell 0 v :=
  mem_iUnion.2 ⟨(show intervalCell 0 from true), by
    rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
    change (1 : Fin 1 → ℝ) 0 = intervalVertex true
    norm_num [intervalVertex]⟩

/-- The edgepath of the interval that crosses its edge once, upwards, from `-1` to `1`. -/
noncomputable def intervalUp :
    Edgepath (Icc (-1 : ℝ) 1) (map 1 intervalEdge (-1)) (map 1 intervalEdge 1) :=
  .cons (edgeTraversal intervalEdge) intervalEdge true (traversesEdge_edgeTraversal _)
    (.nil _ intervalEdge_one_mem)

/-- The edgepath of the interval that crosses its edge upwards and then straight back down,
from `-1` to `-1`. -/
noncomputable def intervalUpDown :
    Edgepath (Icc (-1 : ℝ) 1) (map 1 intervalEdge (-1)) (map 1 intervalEdge (-1)) :=
  .cons (edgeTraversal intervalEdge) intervalEdge true (traversesEdge_edgeTraversal _)
    (.cons (edgeTraversal intervalEdge).symm intervalEdge false
      (traversesEdge_edgeTraversal_symm _) (.nil _ intervalEdge_neg_one_mem))

/-- The one edge of the circle `S¹ = e⁰ ∪ e¹`. -/
def circleEdge : cell (univ : Set Circle) 1 := (show circleCell 1 from ())

/-- The 0-skeleton of the circle `S¹ = e⁰ ∪ e¹` is the vertex `1` alone. -/
theorem coe_circleSkeleton :
    ((skeletonLT (univ : Set Circle) 1 : Subcomplex (univ : Set Circle)) : Set Circle) = {1} := by
  rw [RelCWComplex.coe_skeletonLT, empty_union]
  ext x
  simp only [mem_iUnion, mem_singleton_iff]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
    rw [RelCWComplex.closedCell_zero_eq_singleton] at hj
    exact hj
  · rintro rfl
    exact ⟨0, by norm_num, (show circleCell 0 from ()), by
      rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl⟩

/-- The vertex `1` of the circle lies in its 0-skeleton. -/
theorem one_mem_circleSkeleton : (1 : Circle) ∈ skeletonLT (univ : Set Circle) 1 := by
  change (1 : Circle) ∈ ((skeletonLT (univ : Set Circle) 1 : Subcomplex _) : Set Circle)
  rw [coe_circleSkeleton]
  rfl

/-- Every point of the 0-skeleton of the circle is the vertex `1`. -/
theorem circleSkeleton_val_eq_one
    (y : ((skeletonLT (univ : Set Circle) 1 : Subcomplex (univ : Set Circle)) : Set Circle)) :
    (y : Circle) = 1 :=
  (Set.ext_iff.1 coe_circleSkeleton y).1 y.2

/-- The loop once round the circle, `t ↦ -exp (π (2t - 1) i)`, as a path in the complex `univ`
based at the vertex `1`. -/
noncomputable def circleLoop : Path (⟨1, trivial⟩ : (univ : Set Circle)) ⟨1, trivial⟩ where
  toFun t := ⟨circleCellMap fun _ ↦ 2 * (t : ℝ) - 1, trivial⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    show Continuous fun t : unitInterval ↦
      -Complex.exp (↑(Real.pi * (2 * (t : ℝ) - 1)) * Complex.I)
    fun_prop
  source' := Subtype.ext (circleCellMap_of_abs_eq_one
    (x := fun _ ↦ 2 * ((0 : unitInterval) : ℝ) - 1) (by norm_num))
  target' := Subtype.ext (circleCellMap_of_abs_eq_one
    (x := fun _ ↦ 2 * ((1 : unitInterval) : ℝ) - 1) (by norm_num))

/-- A path that stays at its start point, followed by a middle path, followed by a path that
stays at its end point, is homotopic to the middle path. -/
theorem trans_trans_homotopic_of_const {Y : Type*} [TopologicalSpace Y] {p q r : Y}
    (a : Path p q) (b : Path q r) (c : Path r p) (b' : Path p p) (ha : ∀ t, a t = p)
    (hc : ∀ t, c t = p) (hb : ∀ t, b t = b' t) : (a.trans (b.trans c)).Homotopic b' := by
  obtain rfl : q = p := a.target.symm.trans (ha 1)
  obtain rfl : r = q := c.source.symm.trans (hc 0)
  have ha' : a = Path.refl _ := by ext t; exact ha t
  have hc' : c = Path.refl _ := by ext t; exact hc t
  have hb' : b = b' := by ext t; exact hb t
  subst ha' hc' hb'
  exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)

end

section

open GraphModels

attribute [local instance] circleCWComplex intervalCWComplex circle_isGraph_prepWitness
  interval_isGraph_prepWitness

/-- On the interval `[-1, 1]`, the weak topology makes `{x < 0}` open but not the point `0`: it
is neither indiscrete nor discrete. Catches a weak topology that is `⊤`, `⊥`, or coinduced from
the vertices alone. Catalogue: ht-def-weak-topology. -/
theorem weakTopology_interval_open_sets :
    IsOpen[weakTopology (Icc (-1 : ℝ) 1)] {x | (x : ℝ) < 0} ∧
      ¬ IsOpen[weakTopology (Icc (-1 : ℝ) 1)] {x | (x : ℝ) = 0} := by
  rw [weakTopology_eq_instTopologicalSpaceSubtype]
  refine ⟨isOpen_lt continuous_subtype_val continuous_const, fun h ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 h
  have h0 : (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1) ∈ Subtype.val ⁻¹' t := by
    rw [hts]
    rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht 0 h0
  obtain ⟨y, hy0, hy1, hyε⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 / 2 ∧ y < ε :=
    ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hyt : y ∈ t :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]; exact hyε)
  have hy : (⟨y, by linarith, by linarith⟩ : Icc (-1 : ℝ) 1) ∈ Subtype.val ⁻¹' t := hyt
  rw [hts] at hy
  exact hy0.ne' hy

/-- In the interval `[-1, 1]`, the whole complex (`skeletonLT 2`) is a tree and its two endpoints
(`skeletonLT 1`, the vertices `±1` with no edge) are not. Catches a subgraph tree notion that is
constant, or that asks only nonemptiness. Catalogue: ht-def-tree-graph-theory. -/
theorem subcomplex_isTree_interval :
    (skeletonLT (Icc (-1 : ℝ) 1) 2).IsTree ∧ ¬ (skeletonLT (Icc (-1 : ℝ) 1) 1).IsTree := by
  refine ⟨?_, fun h ↦ ?_⟩
  · show ContractibleSpace ((skeletonLT (Icc (-1 : ℝ) 1) 2 : Subcomplex _) : Set ℝ)
    rw [skeletonLT_two_eq_of_isGraph]
    exact (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num, by norm_num⟩
  have : ContractibleSpace ((skeletonLT (Icc (-1 : ℝ) 1) 1 : Subcomplex _) : Set ℝ) := h
  have hv (b : Bool) :
      intervalVertex b ∈ ((skeletonLT (Icc (-1 : ℝ) 1) 1 : Subcomplex _) : Set ℝ) := by
    rw [RelCWComplex.coe_skeletonLT, empty_union]
    simp only [mem_iUnion]
    exact ⟨0, by norm_num, (show intervalCell 0 from b), by
      rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl⟩
  have h0 : (0 : ℝ) ∉ ((skeletonLT (Icc (-1 : ℝ) 1) 1 : Subcomplex _) : Set ℝ) := by
    rw [RelCWComplex.coe_skeletonLT, empty_union]
    simp only [mem_iUnion, not_exists]
    intro m hm j hj
    obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
    rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hj
    change (0 : ℝ) = intervalVertex j at hj
    cases j <;> norm_num [intervalVertex] at hj
  have hpc : IsPreconnected ((skeletonLT (Icc (-1 : ℝ) 1) 1 : Subcomplex _) : Set ℝ) :=
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  exact h0 (hpc.Icc_subset (hv false) (hv true)
    ⟨by norm_num [intervalVertex], by norm_num [intervalVertex]⟩)

/-- The standard traversal of the edge of the interval traverses it upwards and not downwards.
Catches a traversal notion that ignores the orientation `up`, or is constant. Catalogue:
ht-def-edge-path-graph-theory. -/
theorem traversesEdge_interval_up_not_down :
    TraversesEdge (edgeTraversal intervalEdge) intervalEdge true ∧
      ¬ TraversesEdge (edgeTraversal intervalEdge) intervalEdge false := by
  refine ⟨traversesEdge_edgeTraversal intervalEdge, fun h ↦ ?_⟩
  have hup := (traversesEdge_edgeTraversal intervalEdge).2
  have hdown := h.2
  rw [if_pos rfl] at hup
  rw [if_neg Bool.false_ne_true] at hdown
  have h1 : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ∈ Ioo 0 1 :=
    ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩
  have h2 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Ioo 0 1 :=
    ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩
  have h12 : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) <
      ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.mk_lt_mk.2 (by norm_num)
  exact lt_asymm (hup h1 h2 h12) (hdown h1 h2 h12)

/-- The path of the edgepath that crosses the edge of the interval up and back down is at `-1/2`
at time `1/8` (a quarter of the way up the edge): the first traversal is run first, at double
speed. Catches a constant path (value `-1`) or the reversed order. Catalogue:
ht-def-edge-path-graph-theory. -/
theorem toPath_intervalUpDown_eighth : intervalUpDown.toPath eighth = -1 / 2 := by
  simp only [intervalUpDown, Edgepath.toPath]
  rw [Path.trans_apply, dif_pos (show ((eighth : unitInterval) : ℝ) ≤ 1 / 2 by
    change (1 / 8 : ℝ) ≤ 1 / 2; norm_num)]
  change 2 * (2 * (1 / 8 : ℝ)) - 1 = -1 / 2
  norm_num

/-- The edgepath that crosses the edge of the interval up and back down has the two steps
`(e, up)` and `(e, down)`, in that order. Catches an empty or reversed step list. Catalogue:
ht-def-edge-path-graph-theory. -/
theorem steps_intervalUpDown :
    intervalUpDown.steps = [(intervalEdge, true), (intervalEdge, false)] :=
  rfl

/-- Crossing the edge of the interval once is nonbacktracking; crossing it up and straight back
down is not. Catches a constant nonbacktracking predicate. Catalogue:
ht-def-edge-path-graph-theory. -/
theorem isNonbacktracking_interval :
    intervalUp.IsNonbacktracking ∧ ¬ intervalUpDown.IsNonbacktracking := by
  refine ⟨?_, ?_⟩ <;>
    simp [Edgepath.IsNonbacktracking, Edgepath.steps, intervalUp, intervalUpDown]

/-- The standard traversal of the edge of the interval is at `2 · (1/8) - 1 = -3/4` at time `1/8`.
Catches a non-affine, shifted or half-speed parametrisation. Catalogue:
ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
theorem edgeTraversal_interval_eighth : edgeTraversal intervalEdge eighth = -3 / 4 := by
  change 2 * (1 / 8 : ℝ) - 1 = -3 / 4
  norm_num

/-- In the circle `S¹ = e⁰ ∪ e¹` with the vertex alone as maximal tree, the loop of the edge,
crossed upwards, is the class of the loop once round the circle. Catches a loop that is the
identity (the class of the constant loop), or that leaves out the edge. Catalogue:
ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
theorem edgeLoop_circle_eq_circleLoop :
    edgeLoop circle_maximalTree_prepWitness one_mem_circleSkeleton circleEdge true =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk circleLoop) := by
  simp only [edgeLoop, cond_true]
  refine congrArg FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.eq.2
    (trans_trans_homotopic_of_const _ _ _ _ (fun t ↦ ?_) (fun t ↦ ?_) fun t ↦ ?_))
  · refine Subtype.ext ?_
    simp only [Path.map_coe, Function.comp_apply, Set.coe_inclusion]
    exact circleSkeleton_val_eq_one _
  · refine Subtype.ext ?_
    simp only [Path.map_coe, Function.comp_apply, Set.coe_inclusion]
    exact circleSkeleton_val_eq_one _
  · refine Subtype.ext ?_
    show edgeTraversal circleEdge t = circleCellMap fun _ ↦ 2 * (t : ℝ) - 1
    rfl

end

/-- In an indiscrete space, a CW complex with two 0-cells is not a graph: `IsGraph` asks the
ambient space to be Hausdorff, and an indiscrete Hausdorff space has at most one point, so at most
one 0-cell. The indiscrete two-point space with two 0-cells and no edge is a Mathlib CW complex.
Catches a graph notion without the Hausdorff field, under which that space is a graph.
Catalogue: ht-def-graph. -/
theorem not_isGraph_indiscrete_pair :
    ∀ (X : Type) [TopologicalSpace X] [IndiscreteTopology X] (C : Set X) [CWComplex C],
      Nat.card (cell C 0) = 2 → ¬ IsGraph C := by
  intro X _ _ C _ h2 hG
  have : T2Space X := hG.t2Space
  obtain ⟨v, w, hvw, -⟩ := Nat.card_eq_two_iff.1 h2
  exact hvw (RelCWComplex.injective_map_zero C (Inseparable.all _ _).eq)

/-- In an indiscrete space, a CW complex with two 0-cells is not a tree, although it is
contractible and has no cells of dimension `≥ 1`: it is not a graph. Catches a tree notion over a
graph notion without the Hausdorff field, under which the indiscrete two-point space with two
0-cells and no edge is a tree. Catalogue: ht-def-tree-graph-theory. -/
theorem not_isTree_indiscrete_pair :
    ∀ (X : Type) [TopologicalSpace X] [IndiscreteTopology X] (C : Set X) [CWComplex C],
      Nat.card (cell C 0) = 2 → ¬ IsTree C := by
  intro X _ _ C _ h2 hT
  have : T2Space X := hT.isGraph.t2Space
  obtain ⟨v, w, hvw, -⟩ := Nat.card_eq_two_iff.1 h2
  exact hvw (RelCWComplex.injective_map_zero C (Inseparable.all _ _).eq)

/-- In an indiscrete space, no subgraph of a graph with two 0-cells is a maximal tree: there is
no such graph. Catches a maximal-tree notion over a graph notion without the Hausdorff field, under
which the whole indiscrete two-point space, two 0-cells and no edge, is a maximal tree in itself.
Catalogue: ht-def-maximal-tree. -/
theorem not_isMaximalTree_indiscrete_pair :
    ∀ (X : Type) [TopologicalSpace X] [IndiscreteTopology X] (C : Set X) [CWComplex C]
      [IsGraph C] (T : Subcomplex C), Nat.card (cell C 0) = 2 → ¬ T.IsMaximalTree := by
  intro X _ _ C _ hG _ h2 _
  have : T2Space X := hG.t2Space
  obtain ⟨v, w, hvw, -⟩ := Nat.card_eq_two_iff.1 h2
  exact hvw (RelCWComplex.injective_map_zero C (Inseparable.all _ _).eq)

/-- Follows `isGraph_mk_isEmpty_cell`, which the Hausdorff field of `IsGraph` leaves ill-typed
(no `T2Space X` in scope): in a Hausdorff space, a CW complex with no cells in any dimension
`n ≥ 2` is a graph, and that vanishing is exactly the field `isEmpty_cell`. Catches an off-by-one
bound (no cells of dimension `≥ 3`, admitting 2-cells), under which `h` is not a valid field.
Catalogue: ht-def-graph. -/
theorem isGraph_mk_isEmpty_cell_of_t2Space [T2Space X]
    (h : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell C n)) : (IsGraph.mk h).isEmpty_cell = h :=
  rfl

section

open GraphModels

attribute [local instance] intervalCWComplex interval_isGraph_prepWitness

/-- In the interval `[-1, 1] ⊆ ℝ`, a Hausdorff graph with two vertices `±1` and one edge, the
whole complex (`skeletonLT 2`) is a maximal tree: a sound, non-degenerate object still meets the
`IsGraph`, and the trees over it. Catches a Hausdorff field that no real graph meets.
Catalogue: ht-def-maximal-tree. -/
theorem interval_isMaximalTree_two :
    (skeletonLT (Icc (-1 : ℝ) 1) 2).IsMaximalTree := by
  refine ⟨subcomplex_isTree_interval.1, ?_⟩
  ext v
  simp only [RelCWComplex.skeletonLT_I, mem_ofPred_eq, mem_univ, iff_true, Nat.cast_zero]
  exact_mod_cast (show (0 : ℕ) < 2 by norm_num)

end

end Topology.CWComplex.Sanity
