import Canon.Lemmas.Clasper.DistinctPieces
import Canon.Lemmas.Clasper.EuclideanFlatY
import Canon.Lemmas.Published5.CutClasper
import Canon.Lemmas.Published5.CutHomeomorph
import Canon.Published5.EdgeCut
import Canon.Published5.EdgeCut.Witnesses.LongEdge

/-!
# Tests for the cut of an edge of a clasper

* The two new leaves form a Hopf link, each new edge ends in one of them, and outside a compact part
  of the window the two new edges make up the old one.  In the window they are the model, up to a
  homeomorphism supported there, so neither of them is twisted.
* A cut gives one edge and two leaves more.
* Every edge of a graph clasper without disk-leaves can be cut, if its star charts do not turn the
  bands over.  An example with disk-leaves is the edge between two of them.
-/

namespace Published5.EdgeCutSanity

open Set
open scoped Manifold ContDiff

noncomputable section

/-- Coordinates on a window in an oriented manifold are none for the opposite orientation. -/
theorem not_isWindowChart_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {κ : ℝ × ℂ → M}
    (h : IsWindowChart o κ) : ¬ IsWindowChart (-o) κ := fun h' => by
  have h0 : (0 : ℝ × ℂ) ∈ cutWindow := by simp [cutWindow]
  exact (h.2.2 0 h0).not_neg (h'.2.2 0 h0)

/-! ### The new clasper has one more edge and two more leaves -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

omit [TopologicalSpace M] in
theorem injective_image {κ : ℝ × ℂ → M} (hκ : InjOn κ cutWindow) {S : Bool → Set (ℝ × ℂ)}
    (hS : ∀ b, S b ⊆ cutWindow) (hne : S false ≠ S true) :
    Function.Injective fun b => κ '' S b := by
  have key : κ '' S false ≠ κ '' S true := fun h =>
    hne ((hκ.image_eq_image_iff (hS _) (hS _)).1 h)
  intro b b' h
  cases b <;> cases b'
  · rfl
  · exact (key h).elim
  · exact (key h.symm).elim
  · rfl

/-- The new leaves are not among the old ones. -/
theorem image_cutLeaf_notMem_range {G : Clasper.GraphClasper o γ} {e : Fin G.numEdges}
    {κ κ' : ℝ × ℂ → M} (hW : κ '' cutWindow = κ' '' cutWindow)
    (hG : κ '' cutWindow ∩ G.carrier = κ '' uncutBand ∧ κ '' uncutBand ⊆ G.edge e) (b : Bool) :
    κ' '' cutLeaf b ∉ range G.leaf := by
  rintro ⟨i, hi⟩
  refine G.not_leaf_subset_edge i e fun x hx =>
    hG.2 (hG.1.subset ⟨?_, G.leaf_subset_carrier i hx⟩)
  rw [hi] at hx
  exact hW ▸ image_mono (cutLeaf_subset b) hx

/-- **The count of the leaves.** Cutting an edge gives two leaves more. -/
theorem numLeaves_eq {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}
    (h : IsEdgeCut G e G') : G'.numLeaves = G.numLeaves + 2 := by
  obtain ⟨f, κ, κ', -, hκ', ⟨hW, -⟩, -, hG, hl, -⟩ := h
  have hd : Disjoint (range G.leaf) (range fun b => κ' '' cutLeaf b) := by
    rw [disjoint_right]
    rintro _ ⟨b, rfl⟩
    exact image_cutLeaf_notMem_range hW hG b
  have h1 := congrArg Set.ncard hl
  rwa [ncard_union_eq hd, G'.ncard_range_leaf, G.ncard_range_leaf, ← image_univ,
    ncard_image_of_injective _ (injective_image hκ'.2.1 cutLeaf_subset cutLeaf_ne),
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h1

/-- **The count of the edges.** Cutting an edge gives one edge more. -/
theorem numEdges_eq {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}
    (h : IsEdgeCut G e G') : G'.numEdges = G.numEdges + 1 := by
  obtain ⟨f, κ, κ', -, hκ', -, -, -, -, -, -, he, hs, -⟩ := h
  refine Clasper.GraphClasper.numEdges_eq_add_one (fun b b' hb => ?_) he
  refine injective_image hκ'.2.1 cutStub_subset cutStub_ne ?_
  change G'.edge (f b) = G'.edge (f b') at hb
  beta_reduce
  rw [← hs, ← hs, hb]

/-- Cutting an edge changes neither the number of disk-leaves nor that of nodes. -/
theorem numNodes_eq {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}
    (h : IsEdgeCut G e G') :
    G'.numDiskLeaves = G.numDiskLeaves ∧ G'.numNodes = G.numNodes := by
  obtain ⟨f, κ, κ', -, -, -, -, -, -, hd, hn, -⟩ := h
  rw [← G'.ncard_range_diskLeaf, hd, ← G'.ncard_range_node, hn, G.ncard_range_diskLeaf,
    G.ncard_range_node]
  exact ⟨rfl, rfl⟩

/-! ### The two halves of the edge -/

/-- **The change takes place inside the window.**  Near the two ends of the window the new edges are
the old edge; so outside a compact part of the window the old edge is the union of the two new
ones. -/
theorem exists_isCompact_diff_eq :
    (∀ p : ℝ × ℂ, 4 ≤ |p.2.re| → (p ∈ uncutBand ↔ p ∈ cutStub false ∪ cutStub true)) ∧
    ∀ {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}, IsEdgeCut G e G' →
      ∃ (f : Bool → Fin G'.numEdges) (κ : ℝ × ℂ → M) (K : Set (ℝ × ℂ)), IsWindowChart o κ ∧
        Disjoint (κ '' cutWindow) γ ∧ IsCompact K ∧ K ⊆ cutWindow ∧
        (G'.edge (f false) ∪ G'.edge (f true)) \ κ '' K = G.edge e \ κ '' K := by
  refine ⟨fun p => mem_uncutBand_iff, fun {G G' e} h => ?_⟩
  obtain ⟨f, κ, κ', hκ, hκ', ⟨hW, K₀, hK₀, hK₀W, heq⟩, hγ, ⟨hG, he⟩, -, -, -, -, hs, hout⟩ := h
  let K₁ : Set (ℝ × ℂ) := {p | |p.1| ≤ 21 / 40 ∧ |p.2.re| ≤ 4 ∧ |p.2.im| ≤ 21 / 10}
  have hK₁W : K₁ ⊆ cutWindow := fun p hp =>
    ⟨hp.1.trans_lt (by norm_num), hp.2.1.trans_lt (by norm_num), hp.2.2.trans_lt (by norm_num)⟩
  have hK₁ : IsCompact K₁ := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : Continuous fun p : ℝ × ℂ => |p.1| := by fun_prop
      have h2 : Continuous fun p : ℝ × ℂ => |p.2.re| := by fun_prop
      have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| := by fun_prop
      exact (isClosed_le h1 continuous_const).inter
        ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 7)).subset fun p hp => ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le (hp.1.trans (by norm_num)) ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      linarith [hp.2.1, hp.2.2]
  refine ⟨f, κ, K₀ ∪ K₁, hκ, hγ, hK₀.union hK₁, union_subset hK₀W hK₁W, ?_⟩
  have key : ∀ p ∉ K₁, p ∈ uncutBand ↔ p ∈ cutStub false ∪ cutStub true := fun p hp => by
    by_cases h4 : 4 ≤ |p.2.re|
    · exact mem_uncutBand_iff h4
    · refine iff_of_false (fun h => hp ⟨?_, (not_le.1 h4).le, h.2.2⟩) fun h => hp ?_
      · rw [h.2.1, abs_zero]
        norm_num
      · have h5 := h.elim abs_le_of_mem_cutStub abs_le_of_mem_cutStub
        exact ⟨h5.1, (not_le.1 h4).le, h5.2⟩
  ext x
  by_cases hx : x ∈ κ '' cutWindow
  · obtain ⟨p, hp, rfl⟩ := hx
    by_cases hpK : p ∈ K₀ ∪ K₁
    · exact iff_of_false (fun h => h.2 (mem_image_of_mem _ hpK))
        fun h => h.2 (mem_image_of_mem _ hpK)
    have hstub : ∀ b, κ p ∈ G'.edge (f b) ↔ p ∈ cutStub b := fun b => by
      rw [← hκ'.2.1.mem_image_iff (cutStub_subset b) hp, ← hs b,
        ← heq ⟨hp, fun h => hpK (.inl h)⟩]
      exact ⟨fun h => ⟨mem_image_of_mem _ hp, h⟩, fun h => h.2⟩
    have hband : κ p ∈ G.edge e ↔ p ∈ uncutBand := by
      constructor
      · intro h
        have h1 := hG.subset ⟨mem_image_of_mem _ hp, Or.inr (mem_iUnion_of_mem e h)⟩
        exact (hκ.2.1.mem_image_iff (fun q hq => hq.1) hp).1 h1
      · exact fun h => he (mem_image_of_mem _ h)
    refine and_congr_left fun _ => ?_
    rw [mem_union, hstub, hstub, hband, key p fun h => hpK (.inr h), mem_union]
  · have h1 := Set.ext_iff.1 hout x
    have h2 : x ∉ κ '' (K₀ ∪ K₁) := fun h => hx (image_mono (union_subset hK₀W hK₁W) h)
    simpa [hx, h2] using h1

/-- A compact part of the window does not reach its ends. -/
theorem exists_notMem_of_isCompact {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hKW : K ⊆ cutWindow)
    (b : Bool) : ∃ p ∈ uncutBand, p ∉ K ∧ p ∉ cutStub b := by
  let q : ℝ → ℝ × ℂ := fun s => (0, ((if b then -s else s : ℝ) : ℂ))
  have hq : Continuous q := by
    cases b
    · exact continuous_const.prodMk Complex.continuous_ofReal
    · exact continuous_const.prodMk (Complex.continuous_ofReal.comp continuous_neg)
  have hre : ∀ s, |(q s).2.re| = |s| := fun s => by
    cases b
    · rfl
    · exact abs_neg s
  have h5 : q 5 ∉ K := fun h => by
    have := (hKW h).2.1
    rw [hre, abs_of_pos (by norm_num)] at this
    exact lt_irrefl _ this
  have h1 : ∀ᶠ s in nhdsWithin (5 : ℝ) (Iio 5), q s ∉ K :=
    (hq.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h5)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, hs, h4, h6⟩ := (h1.and (Ioo_mem_nhdsLT (show (4 : ℝ) < 5 by norm_num))).exists
  have him : (q s).2.im = 0 := by simp [q]
  refine ⟨q s, ⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩, hs, ?_⟩
  · simp [q]
  · rwa [hre, abs_of_pos (by linarith)]
  · rw [him]
    norm_num
  · rw [him]
    norm_num
  · rintro ⟨p, ⟨-, -, h7, -⟩, e⟩
    have h8 : (cutTurn b p).2.re = if b then -s else s := by rw [e]; simp [q]
    cases b
    · have h9 : p.2.re = s := h8
      linarith
    · have h9 : -p.2.re = -s := h8
      linarith

/-- Neither of the new edges is the old one. -/
theorem edge_ne_of_eqOn {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}
    {f : Bool → Fin G'.numEdges} {κ κ' : ℝ × ℂ → M} {K : Set (ℝ × ℂ)} (hκ' : InjOn κ' cutWindow)
    (hK : IsCompact K) (hKW : K ⊆ cutWindow) (heq : EqOn κ κ' (cutWindow \ K))
    (he : κ '' uncutBand ⊆ G.edge e)
    (hs : ∀ b, κ '' cutWindow ∩ G'.edge (f b) = κ' '' cutStub b) (b : Bool) :
    G'.edge (f b) ≠ G.edge e := fun h => by
  obtain ⟨p, hp, hpK, hpb⟩ := exists_notMem_of_isCompact hK hKW b
  refine hpb ((hκ'.mem_image_iff (cutStub_subset b) hp.1).1 ?_)
  rw [← hs b, h, ← heq ⟨hp.1, hpK⟩]
  exact ⟨mem_image_of_mem _ hp.1, he (mem_image_of_mem _ hp)⟩

/-- The edge that is cut is the only one that is no longer an edge. -/
theorem edge_mem_range_iff {G G' : Clasper.GraphClasper o γ} {e a : Fin G.numEdges}
    (h : IsEdgeCut G e G') : G.edge a ∈ range G'.edge ↔ a ≠ e := by
  obtain ⟨f, κ, κ', -, hκ', ⟨-, K, hK, hKW, heq⟩, -, hG, -, -, -, hf, hs, -⟩ := h
  constructor
  · rintro h rfl
    by_cases h1 : G.edge a ∈ range (G'.edge ∘ f)
    · obtain ⟨b, hb⟩ := h1
      exact edge_ne_of_eqOn hκ'.2.1 hK hKW heq hG.2 hs b hb
    · exact (hf.subset ⟨h, h1⟩).2 rfl
  · exact fun h => (hf.superset ⟨mem_range_self a, fun h1 => h (G.edge_injective h1)⟩).1

/-- A clasper is not made from itself by cutting an edge. -/
theorem not_isEdgeCut_self (G : Clasper.GraphClasper o γ) (e : Fin G.numEdges) :
    ¬ IsEdgeCut G e G := fun h => (edge_mem_range_iff h).1 (mem_range_self e) rfl

/-- **The new pieces.**  The two new edges and the two new leaves are not among the old pieces, and
each new edge ends in just one of the new leaves. -/
theorem exists_new_pieces {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}
    (h : IsEdgeCut G e G') : ∃ (f : Bool → Fin G'.numEdges) (l : Bool → Fin G'.numLeaves),
      (∀ b, G'.edge (f b) ∉ range G.edge ∧ G'.leaf (l b) ∉ range G.leaf) ∧
      ∀ b b', (G'.edge (f b) ∩ G'.leaf (l b')).Nonempty ↔ b = b' := by
  obtain ⟨f, κ, κ', hκ, hκ', ⟨hW, K, hK, hKW, heq⟩, -, hG, hl, -, -, hf, hs, -⟩ := h
  have hl' : ∀ b, ∃ l, G'.leaf l = κ' '' cutLeaf b := fun b =>
    hl.superset (.inr (mem_range_self b))
  choose l hl' using hl'
  refine ⟨f, l, fun b => ⟨fun h1 => ?_, ?_⟩, fun b b' => ?_⟩
  · exact (hf.superset ⟨h1, edge_ne_of_eqOn hκ'.2.1 hK hKW heq hG.2 hs b⟩).2 (mem_range_self b)
  · rw [hl']
    exact image_cutLeaf_notMem_range hW hG b
  · have h1 : G'.edge (f b) ∩ G'.leaf (l b') = κ' '' (cutStub b ∩ cutLeaf b') := by
      rw [hκ'.2.1.image_inter (cutStub_subset b) (cutLeaf_subset b'), ← hs b, hl']
      exact subset_antisymm (fun x hx => ⟨⟨hW ▸ image_mono (cutLeaf_subset b') hx.2, hx.1⟩, hx.2⟩)
        fun x hx => ⟨hx.1.2, hx.2⟩
    rw [h1, image_nonempty]
    constructor
    · rintro ⟨p, hp, hp'⟩
      by_contra hb
      refine disjoint_left.1 (disjoint_cutStub_cutLeaf b) hp ?_
      rwa [Bool.eq_not_of_ne (Ne.symm hb)] at hp'
    · rintro rfl
      rw [cutStub_inter_cutLeaf]
      have h2 : -(((-3 : ℝ) : ℂ) + 1) = 2 := by
        push_cast
        norm_num
      refine ⟨cutTurn b (0, (-3 : ℝ)), ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
      · simp
      · rw [h2]
        refine ⟨rfl, by norm_num, fun k => (Complex.re_le_norm _).trans ?_⟩
        rw [norm_mul, Complex.norm_conj, Clasper.norm_slotDir]
        norm_num
      · rw [← norm_neg, h2]
        norm_num
      · rw [abs_re_cutTurn]
        simp

/-- **The new leaves form a Hopf link.**  Curves that run once counterclockwise around them, in
coordinates which preserve the orientation, have linking integral `4π`, that is linking number `1`.
For the two knots at an edge, by which surgery on a clasper is defined, it is the opposite. -/
theorem exists_hopfLink :
    ((∀ b t, hopfCore b t ∈ cutLeaf b) ∧
      Clasper.modelLinking (hopfCore false) (hopfCore true) = 4 * Real.pi ∧
      Clasper.modelLinking (fun s => Clasper.stdTube (s, 0))
        (fun t => Clasper.stdFlip false (Clasper.stdTube (t, 0))) = -(4 * Real.pi)) ∧
    (∀ κ, IsWindowChart o κ → ¬ IsWindowChart (-o) κ) ∧
    ∀ {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges}, IsEdgeCut G e G' →
      ∃ (l : Bool → Fin G'.numLeaves) (κ : ℝ × ℂ → M), IsWindowChart o κ ∧
        Disjoint (κ '' cutWindow) γ ∧
        ∀ b, G'.leaf (l b) ∉ range G.leaf ∧ ∀ t, κ (hopfCore b t) ∈ G'.leaf (l b) := by
  refine ⟨⟨hopfCore_mem_cutLeaf, modelLinking_hopfCore, Clasper.modelLinking_stdTube_stdFlip⟩,
    fun κ => not_isWindowChart_neg, ?_⟩
  rintro G G' e ⟨f, κ, κ', -, hκ', ⟨hW, -⟩, hγ, hG, hl, -⟩
  have hl' : ∀ b, ∃ l, G'.leaf l = κ' '' cutLeaf b := fun b =>
    hl.superset (.inr (mem_range_self b))
  choose l hl' using hl'
  refine ⟨l, κ', hκ', hW ▸ hγ, fun b => ⟨?_, fun t => ?_⟩⟩ <;> rw [hl']
  · exact image_cutLeaf_notMem_range hW hG b
  · exact mem_image_of_mem _ (hopfCore_mem_cutLeaf b t)

/-- **The two new edges are not twisted.**  A homeomorphism which moves nothing outside a compact
part of the window carries the new leaves and edges to the model in the coordinates of the band. -/
theorem exists_homeomorph {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ : Set M}
    {G G' : Clasper.GraphClasper o γ} {e : Fin G.numEdges} (h : IsEdgeCut G e G') :
    ∃ (f : Bool → Fin G'.numEdges) (l : Bool → Fin G'.numLeaves) (κ : ℝ × ℂ → M) (Φ : M ≃ₜ M)
      (K : Set (ℝ × ℂ)), IsWindowChart o κ ∧
      (κ '' cutWindow ∩ G.carrier = κ '' uncutBand ∧ κ '' uncutBand ⊆ G.edge e) ∧
      (IsCompact K ∧ K ⊆ cutWindow ∧ ∀ x ∉ κ '' K, Φ x = x) ∧
      ∀ b, Φ '' G'.leaf (l b) = κ '' cutLeaf b ∧
        κ '' cutWindow ∩ Φ '' G'.edge (f b) = κ '' cutStub b := by
  obtain ⟨f, κ, κ', hκ, hκ', ⟨hW, K, hK, hKW, heq⟩, -, hG, hl, -, -, -, hs, -⟩ := h
  obtain ⟨Φ, hΦ, hΦK⟩ := hκ.exists_homeomorph hκ' hW hK hKW heq
  choose l hl' using fun b => hl.superset (.inr (mem_range_self b))
  refine ⟨f, l, κ, Φ, K, hκ, hG, ⟨hK, hKW, hΦK⟩, fun b => ⟨?_, ?_⟩⟩
  · rw [hl', hΦ _ (cutLeaf_subset b)]
  · have h1 := hΦ _ subset_rfl
    rw [← hW] at h1
    rw [← hΦ _ (cutStub_subset b), ← hs b, image_inter Φ.injective, h1]

/-! ### Every edge can be cut -/

/-- **Every edge can be cut**, in a graph clasper without disk-leaves whose star charts do not turn
the bands over. -/
theorem exists_isEdgeCut {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {G : Clasper.GraphClasper o (∅ : Set M)}
    (hG : G.numDiskLeaves = 0)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o ∅ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ)
    (e : Fin G.numEdges) : ∃ G', IsEdgeCut G e G' := by
  obtain ⟨G', f, κ, hpos, hinj, hturn, hcar, hedge, hleaf, hd, hnode, hedges, hstub⟩ :=
    exists_cutClasper hG h e
  have hW : ∀ p ∈ cutWindow, |p.1| < 1 ∧ |p.2.re| < 9 := fun p hp =>
    ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hκ : IsWindowChart o (κ false) := ⟨fun p hp =>
      (hpos false p (hW p hp).1 (hW p hp).2).1.contMDiffWithinAt, (hinj false).mono hW,
    fun p hp => (hpos false p (hW p hp).1 (hW p hp).2).2⟩
  have hturn' : ∀ b, ∀ S : Set (ℝ × ℂ), (∀ p ∈ S, |p.1| < 1 ∧ |p.2.re| < 9) →
      κ b '' S = κ false '' (cutTurn b '' S) := fun b S hS => by
    rw [← image_comp]
    refine image_congr fun p hp => ?_
    cases b
    · rfl
    · exact hturn p (hS p hp).1 (hS p hp).2
  let S : Set (ℝ × ℂ) := {p | p.1 = Real.smoothTransition (p.2.re + 4) * (p.2.im / 4) ∧
    -6 ≤ p.2.re ∧ p.2.re ≤ -3 ∧ |p.2.im| ≤ 21 / 10}
  have hS : ∀ p ∈ S, |p.1| < 1 ∧ |p.2.re| < 9 := fun p ⟨h1, h2, h3, h4⟩ =>
    ⟨h1 ▸ (abs_tilt_le h4).trans_lt (by norm_num), abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hS' : ∀ b, cutTurn b '' S ⊆ {p | |p.1| < 1 ∧ |p.2.re| < 9} := by
    rintro (_ | _) _ ⟨p, hp, rfl⟩
    · exact hS p hp
    · exact ⟨(hS p hp).1, (abs_neg p.2.re).trans_lt (hS p hp).2⟩
  refine ⟨G', f, κ false, κ false, hκ, hκ,
    ⟨rfl, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩,
    disjoint_empty _, ⟨?_, ?_⟩, ?_, ?_, hnode, hedges, fun b => ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      have h1 := (hcar p hp.1 (hp.2.1.trans (by norm_num))).1 hx
      exact ⟨p, ⟨hp, h1⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h1⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hp, (hcar p hp.1 (hp.2.1.trans (by norm_num))).2 h1⟩
  · rw [hedge]
    exact image_mono fun p hp => ⟨hp.2.1, hp.1.2.1.le.trans (by norm_num), hp.2.2⟩
  · rw [hleaf]
    refine congrArg (range G.leaf ∪ range ·) (funext fun b => hturn' b _ fun p hp => ?_)
    exact hW p (cutLeaf_subset false ⟨p, hp, rfl⟩)
  · have h1 : IsEmpty (Fin G.numDiskLeaves) := hG ▸ Fin.isEmpty
    have h2 : IsEmpty (Fin G'.numDiskLeaves) := hd ▸ Fin.isEmpty
    rw [range_eq_empty, range_eq_empty]
  · rw [hstub, hturn' b _ hS, ← (hinj false).image_inter hW (hS' b)]
    refine congrArg _ (subset_antisymm ?_ fun p hp => ⟨cutStub_subset b hp, ?_⟩)
    · rintro _ ⟨hp, q, hq, rfl⟩
      refine ⟨q, ⟨hq.1, ?_, hq.2.2⟩, rfl⟩
      cases b
      · exact (abs_lt.1 hp.2.1).1
      · exact neg_lt.1 (abs_lt.1 hp.2.1).2
    · obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, ⟨hq.1, hq.2.1.le.trans' (by norm_num), hq.2.2⟩, rfl⟩
  · have hkey : ∀ p ∉ cutWindow, (p ∈ cutTurn false '' S ∪ cutTurn true '' S ↔
        p.1 = 0 ∧ |p.2.re| ≤ 6 ∧ |p.2.im| ≤ 21 / 10) := fun p hp => by
      have hflat : ∀ q : ℝ × ℂ, q.2.re ≤ -5 →
          Real.smoothTransition (q.2.re + 4) * (q.2.im / 4) = 0 := fun q hq => by
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · replace hp : q ∉ cutWindow := hp
          have h1 : q.2.re ≤ -5 := by
            by_contra h1
            exact hp ⟨(hS q hq).1, abs_lt.2 ⟨not_le.1 h1, by linarith [hq.2.2.1]⟩,
              hq.2.2.2.trans_lt (by norm_num)⟩
          have h2 : |q.2.re| ≤ 6 := abs_le.2 ⟨hq.2.1, by linarith⟩
          exact ⟨hq.1.trans (hflat q h1), h2, hq.2.2.2⟩
        · have h1 : q.2.re ≤ -5 := by
            by_contra h1
            refine hp ⟨(hS q hq).1, (abs_neg q.2.re).trans_lt (abs_lt.2 ⟨not_le.1 h1, ?_⟩),
              (abs_neg q.2.im).trans_lt (hq.2.2.2.trans_lt (by norm_num))⟩
            linarith [hq.2.2.1]
          exact ⟨hq.1.trans (hflat q h1),
            (abs_neg q.2.re).trans_le (abs_le.2 ⟨hq.2.1, by linarith⟩),
            (abs_neg q.2.im).trans_le hq.2.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : 5 ≤ |p.2.re| := by
          by_contra h4
          exact hp ⟨by rw [h1]; norm_num, not_le.1 h4, h3.trans_lt (by norm_num)⟩
        obtain ⟨h5, h6⟩ := abs_le.1 h2
        rcases le_abs.1 h4 with h7 | h7
        · refine .inr ⟨(p.1, -p.2), ⟨h1.trans (hflat (p.1, -p.2) ?_).symm, ?_, ?_, ?_⟩, ?_⟩
          · exact neg_le_neg h7
          · exact neg_le_neg h6
          · exact (neg_le_neg h7).trans (by norm_num)
          · exact (abs_neg p.2.im).trans_le h3
          · exact Prod.ext rfl (neg_neg p.2)
        · have h8 : p.2.re ≤ -5 := by linarith
          exact .inl ⟨p, ⟨h1.trans (hflat p h8).symm, h5, by linarith, h3⟩, rfl⟩
    rw [hstub, hstub, hturn' false S hS, hturn' true S hS, ← image_union, hedge]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      exact ⟨⟨p, (hkey p fun h => hx (mem_image_of_mem _ h)).1 hp, rfl⟩, hx⟩
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      exact ⟨⟨p, (hkey p fun h => hx (mem_image_of_mem _ h)).2 hp, rfl⟩, hx⟩

/-- The edges of the flat Y-clasper in Euclidean space can be cut. -/
theorem exists_isEdgeCut_euclidean : ∃ G : Clasper.GraphClasper (Manifold.Orientation.euclidean 3)
    (∅ : Set (EuclideanSpace ℝ (Fin 3))), G.numNodes = 1 ∧ G.numEdges = 3 ∧
      ∀ e, ∃ G', IsEdgeCut G e G' := by
  obtain ⟨G, ends, χ, h, -, h0, h1, h2⟩ := Clasper.exists_flatY_euclidean
  exact ⟨G, h1, h2, fun e => exists_isEdgeCut h0 h e⟩

open Clasper in
/-- **A cut edge.**  The long edge between two disk-leaves, cut in the standard window, gives two
edges, each from a disk-leaf to one of two linked leaves. -/
theorem isEdgeCut_longEdge : IsEdgeCut longEdge (0 : Fin 1) twoEdges := by
  have hedge : ∀ b : Bool, twoEdges.edge (if b then (1 : Fin 2) else (0 : Fin 2)) =
      cutTurn b '' {p | p.1 = tiltHeight p.2 ∧ -(31 / 5) ≤ p.2.re ∧ p.2.re ≤ -3 ∧
        |p.2.im| ≤ 21 / 10} := fun b => by
    cases b
    · exact halfEdge_edge false 0
    · exact halfEdge_edge true 0
  refine ⟨fun b => if b then (1 : Fin 2) else (0 : Fin 2), id, id, isWindowChart_id,
    isWindowChart_id, ⟨rfl, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, ?_, ⟨?_, ?_⟩, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_id, disjoint_left]
    rintro p ⟨-, h1, -⟩ (h2 | h2)
    · rw [h2] at h1
      norm_num at h1
    · rw [h2] at h1
      norm_num at h1
  · rw [image_id, image_id, longEdge_carrier, image_union, image_union]
    have h0 := longEdge_edge 0
    change bandStretch (56 / 5) (-(41 / 5)) '' stdBand = _ at h0
    rw [h0]
    ext p
    constructor
    · rintro ⟨hw, (⟨q, hq, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩) | ⟨h1, h2, h3⟩⟩
      · exfalso
        have h1 := re_le_two_of_mem_stdDisc hq
        rw [bandStretch_of_le _ _ h1] at hw
        have h2 := (abs_lt.1 hw.2.1).1
        norm_num at h2
        linarith
      · exfalso
        have h1 := re_le_two_of_mem_stdDisc hq
        rw [stdFlip_false, bandStretch_of_ge] at hw
        · have h2 := (abs_lt.1 hw.2.1).2
          norm_num at h2
          linarith
        · norm_num
          linarith
      · exact ⟨hw, h1, h3⟩
    · rintro ⟨hw, h1, h3⟩
      exact ⟨hw, Or.inr ⟨h1, hw.2.1.le.trans (by norm_num), h3⟩⟩
  · rw [image_id]
    rintro p ⟨hw, h1, h3⟩
    exact (longEdge_edge 0).superset ⟨h1, hw.2.1.le.trans (by norm_num), h3⟩
  · have h1 : range longEdge.leaf = ∅ := range_eq_empty_iff.2 (Fin.isEmpty : IsEmpty (Fin 0))
    rw [h1, empty_union]
    exact range_append_const (S := fun b => id '' cutLeaf b)
      (fun l => (halfEdge_leaf false l).trans (image_id _).symm)
      (fun l => (halfEdge_leaf true l).trans (image_id _).symm)
  · refine (range_append_const (S := fun b => bandStretch (56 / 5) (-(41 / 5)) ''
      ((if b then stdFlip false else id) '' stdDisc)) (halfEdge_diskLeaf false)
      (halfEdge_diskLeaf true)).trans ?_
    ext S
    constructor
    · rintro ⟨b, rfl⟩
      cases b
      · exact ⟨(0 : Fin 2), rfl⟩
      · exact ⟨(1 : Fin 2), rfl⟩
    · rintro ⟨d, rfl⟩
      change Fin 2 at d
      fin_cases d
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  · have h1 : range twoEdges.node = ∅ := range_eq_empty_iff.2 (Fin.isEmpty : IsEmpty (Fin 0))
    have h2 : range longEdge.node = ∅ := range_eq_empty_iff.2 (Fin.isEmpty : IsEmpty (Fin 0))
    exact h1.trans h2.symm
  · rw [sdiff_eq_bot_iff.2, sdiff_eq_bot_iff.2]
    · rintro _ ⟨e, rfl⟩
      change Fin 1 at e
      rw [Subsingleton.elim e 0]
      rfl
    · rintro _ ⟨e, rfl⟩
      change Fin 2 at e
      fin_cases e
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  · intro b
    rw [image_id, image_id, hedge]
    ext p
    constructor
    · rintro ⟨hw, q, ⟨h1, h2, h3, h4⟩, rfl⟩
      refine ⟨q, ⟨h1, ?_, h3, h4⟩, rfl⟩
      cases b
      · exact (abs_lt.1 hw.2.1).1
      · have h5 : |(-q.2).re| < 5 := hw.2.1
        rw [Complex.neg_re, abs_neg] at h5
        exact (abs_lt.1 h5).1
    · intro hp
      refine ⟨cutStub_subset b hp, ?_⟩
      obtain ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩ := hp
      exact ⟨q, ⟨h1, by linarith, h3, h4⟩, rfl⟩
  · have h0 : ∀ z : ℂ, z.re ≤ -5 → tiltHeight z = 0 := fun z hz => by
      rw [tiltHeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    have key : ∀ b : Bool, ∀ p ∈ twoEdges.edge (if b then (1 : Fin 2) else (0 : Fin 2)),
        p ∉ cutWindow → p ∈ longEdge.edge (0 : Fin 1) := fun b p hp hw => by
      rw [hedge] at hp
      obtain ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩ := hp
      have h5 : q.2.re ≤ -5 := by
        by_contra h5
        exact hw (cutStub_subset b ⟨q, ⟨h1, not_le.1 h5, h3, h4⟩, rfl⟩)
      rw [h0 _ h5] at h1
      rw [longEdge_edge]
      cases b
      · exact ⟨h1, abs_le.2 ⟨h2, (by linarith : q.2.re ≤ 31 / 5)⟩, h4⟩
      · refine ⟨h1, ?_, ?_⟩
        · change |(-q.2).re| ≤ _
          rw [Complex.neg_re, abs_neg]
          exact abs_le.2 ⟨h2, by linarith⟩
        · change |(-q.2).im| ≤ _
          rwa [Complex.neg_im, abs_neg]
    rw [image_id]
    ext p
    constructor
    · rintro ⟨hp | hp, hw⟩
      · exact ⟨key false p hp hw, hw⟩
      · exact ⟨key true p hp hw, hw⟩
    · rintro ⟨hp, hw⟩
      refine ⟨?_, hw⟩
      rw [longEdge_edge] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have h4 : 5 ≤ |p.2.re| := by
        by_contra h4
        exact hw ⟨by rw [h1, abs_zero]; exact one_pos, not_le.1 h4, h3.trans_lt (by norm_num)⟩
      rcases le_abs.1 h4 with h5 | h5
      · right
        refine (hedge true).superset ⟨(p.1, -p.2), ⟨?_, ?_, ?_, ?_⟩, Prod.ext rfl (neg_neg p.2)⟩
        · change p.1 = tiltHeight (-p.2)
          rw [h1, h0 _ (by rw [Complex.neg_re]; linarith)]
        · change _ ≤ (-p.2).re
          rw [Complex.neg_re]
          linarith [(abs_le.1 h2).2]
        · change (-p.2).re ≤ _
          rw [Complex.neg_re]
          linarith
        · change |(-p.2).im| ≤ _
          rwa [Complex.neg_im, abs_neg]
      · left
        refine (hedge false).superset ⟨p, ⟨?_, (abs_le.1 h2).1, by linarith, h3⟩, rfl⟩
        rw [h1, h0 _ (by linarith)]

end

end Published5.EdgeCutSanity
