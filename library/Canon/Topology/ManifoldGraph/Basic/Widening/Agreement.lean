import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Topology.Instances.AddCircle.Real


open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PartiallyOrientedManifoldGraph

def IsPrintedOrientation (Γ : PartiallyOrientedManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC)
    (b : Bool) : Prop :=
  Γ.label c b = 1

def IsPrintedUnoriented (Γ : PartiallyOrientedManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    Prop :=
  ∀ b, Γ.label c b = 0

/-- The two traversals of a piece differ: the points at parameters `1/4` and `3/4` do. -/
theorem traversal_injective (Γ : ManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    Function.Injective (Γ.traversal c) := by
  have key : Γ.traversal c true ≠ Γ.traversal c false := fun h ↦ by
    have hmem : ∀ s : ℝ, 0 < s → s < 1 → s ∈ ManifoldGraph.cellInterior c := fun s h0 h1 ↦ by
      cases c
      · exact ⟨h0, h1⟩
      · exact ⟨h0.le, h1⟩
    have h2 := (Γ.cell_inj c c (1 / 4) (1 - 1 / 4) (hmem _ (by norm_num) (by norm_num))
      (hmem _ (by norm_num) (by norm_num)) (congrFun h (1 / 4))).2
    norm_num at h2
  intro b b' h
  cases b <;> cases b'
  exacts [rfl, absurd h.symm key, absurd h key, rfl]

/-- The orientation of a piece is the traversal in the direction labelled `1`. -/
theorem orientation_eq_some_iff (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) (b : Bool) :
    Γ.orientation c = some (Γ.traversal c b) ↔ Γ.label c b = 1 := by
  have hn : Γ.label c false = -Γ.label c true := Γ.label_not c true
  have hi : ∀ {a a' : Bool}, Γ.traversal c a = Γ.traversal c a' ↔ a = a' :=
    (traversal_injective Γ.toManifoldGraph c).eq_iff
  unfold PartiallyOrientedManifoldGraph.orientation
  cases b
  · rw [hn]
    generalize Γ.label c true = s
    cases s <;> simp [hi]
  · generalize Γ.label c true = s
    cases s <;> simp [hi]

theorem orientation_eq_none_iff_label_true (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) : Γ.orientation c = none ↔ Γ.label c true = 0 := by
  unfold PartiallyOrientedManifoldGraph.orientation
  generalize Γ.label c true = s
  cases s <;> simp

theorem orientation_eq_none_iff_label (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) (b : Bool) : Γ.orientation c = none ↔ Γ.label c b = 0 := by
  have hn : Γ.label c false = -Γ.label c true := Γ.label_not c true
  rw [orientation_eq_none_iff_label_true]
  cases b
  · rw [hn]
    generalize Γ.label c true = s
    cases s <;> decide
  · rfl

theorem orientation_eq_none_iff_forall (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) : Γ.orientation c = none ↔ ∀ b, Γ.label c b = 0 :=
  ⟨fun h b ↦ (Γ.orientation_eq_none_iff_label c b).1 h,
    fun h ↦ (Γ.orientation_eq_none_iff_label c true).2 (h true)⟩

theorem orientation_eq_some_iff_isPrintedOrientation (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) (b : Bool) :
    Γ.orientation c = some (Γ.traversal c b) ↔ Γ.IsPrintedOrientation c b :=
  Γ.orientation_eq_some_iff c b

theorem orientation_eq_none_iff_isPrintedUnoriented (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) : Γ.orientation c = none ↔ Γ.IsPrintedUnoriented c :=
  Γ.orientation_eq_none_iff_forall c

theorem orientation_isSome_iff_not_isPrintedUnoriented (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) : (Γ.orientation c).isSome ↔ ¬ Γ.IsPrintedUnoriented c := by
  rw [← orientation_eq_none_iff_isPrintedUnoriented, Option.isSome_iff_ne_none]

end PartiallyOrientedManifoldGraph

namespace ManifoldGraph

def openDom (Γ : ManifoldGraph I M) : Fin Γ.nE ⊕ Fin Γ.nC → Set ℝ :=
  Sum.elim (fun _ ↦ Ioo 0 1) fun _ ↦ Ico 0 1

/-- The subspace `X` of `M` is composed of `m` open intervals and `n` circles, parametrised by `f`:
the maps `f` on the interval `(0, 1)` and on the circle `ℝ/ℤ` together form a homeomorphism of the
disjoint union of these intervals and circles onto `X`. -/
def IsComposedOfOpenCells {m n : ℕ} (X : Set M) (f : Fin m ⊕ Fin n → ℝ → M) : Prop :=
  ∃ e : (Fin m × Ioo (0 : ℝ) 1) ⊕ (Fin n × UnitAddCircle) ≃ₜ X,
    (∀ i (s : Ioo (0 : ℝ) 1), (e (.inl (i, s)) : M) = f (.inl i) s) ∧
      ∀ j (s : ℝ), (e (.inr (j, (s : UnitAddCircle))) : M) = f (.inr j) s

variable (Γ : ManifoldGraph I M)

theorem openDom_subset_dom (c : Fin Γ.nE ⊕ Fin Γ.nC) : Γ.openDom c ⊆ Γ.dom c := by
  rcases c with i | j
  · exact Ioo_subset_Icc_self
  · exact subset_univ _

theorem openDom_ne_dom (c : Fin Γ.nE ⊕ Fin Γ.nC) : Γ.openDom c ≠ Γ.dom c := by
  rcases c with i | j
  · intro h
    have h0 : (0 : ℝ) ∈ Γ.openDom (.inl i) := by
      rw [h]
      simp [dom]
    simp [openDom] at h0
  · intro h
    have h1 : (1 : ℝ) ∈ Γ.openDom (.inr j) := by
      rw [h]
      simp [dom]
    simp [openDom] at h1

theorem path_image_dom_diff_V (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    Γ.path c '' Γ.dom c \ Γ.V = Γ.path c '' Γ.openDom c := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hV⟩
    rcases c with i | j
    · simp only [dom, Sum.elim_inl, mem_Icc] at ht
      refine ⟨t, ?_, rfl⟩
      show t ∈ Ioo 0 1
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · rintro rfl
        exact hV (by simpa [path] using Γ.edge_end_mem i false)
      · rintro rfl
        exact hV (by simpa [path] using Γ.edge_end_mem i true)
    · obtain ⟨s, hs, hts⟩ := (Γ.periodic_loop j).exists_mem_Ico₀ one_pos t
      exact ⟨s, hs, hts.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, Γ.openDom_subset_dom c ht, rfl⟩, fun h ↦ Γ.cell_notMem c t ht (Or.inl h)⟩

theorem path_inl_image_dom (i : Fin Γ.nE) :
    Γ.path (.inl i) '' Γ.dom (.inl i) =
      Γ.path (.inl i) '' Γ.openDom (.inl i) ∪ {Γ.edge i 0, Γ.edge i 1} := by
  simp only [path, dom, openDom, Sum.elim_inl]
  rw [← Ico_insert_right zero_le_one, ← Ioo_insert_left zero_lt_one, image_insert_eq,
    image_insert_eq]
  ext x
  simp only [mem_insert_iff, mem_union, mem_singleton_iff]
  tauto

theorem path_inr_image_dom (j : Fin Γ.nC) :
    Γ.path (.inr j) '' Γ.dom (.inr j) = Γ.path (.inr j) '' Γ.openDom (.inr j) := by
  rw [← Γ.path_image_dom_diff_V (.inr j), eq_comm, sdiff_eq_left, disjoint_left]
  rintro x ⟨t, -, rfl⟩ hV
  obtain ⟨s, hs, hts⟩ := (Γ.periodic_loop j).exists_mem_Ico₀ one_pos t
  have hs' : Γ.path (.inr j) s ∈ Γ.V := by
    rw [show Γ.path (.inr j) s = Γ.path (.inr j) t from hts.symm]
    exact hV
  exact Γ.cell_notMem (.inr j) s hs (Or.inl hs')

end ManifoldGraph

namespace ComplementaryLemmas.OpenCells

variable (Γ : ManifoldGraph I M)

/-- The parametrisation of a graph without its vertices: the edges by `(0, 1)` and the loops by the
circle. -/
noncomputable def pieces : (Fin Γ.nE × Ioo (0 : ℝ) 1) ⊕ (Fin Γ.nC × UnitAddCircle) → M :=
  Sum.elim (fun p ↦ Γ.edge p.1 p.2) fun p ↦ (Γ.periodic_loop p.1).lift p.2

theorem continuous_loop_lift (j : Fin Γ.nC) : Continuous (Γ.periodic_loop j).lift :=
  continuous_coinduced_dom.2 (Γ.contMDiff_loop j).continuous

theorem continuous_pieces : Continuous (pieces Γ) := by
  refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun i ↦ ?_,
    continuous_prod_of_discrete_left.2 fun j ↦ continuous_loop_lift Γ j⟩
  exact continuousOn_iff_continuous_domRestrict.1
    ((Γ.contMDiffOn_edge i).continuousOn.mono Ioo_subset_Icc_self)

theorem pieces_injective : Function.Injective (pieces Γ) := by
  rintro (⟨i, s⟩ | ⟨j, x⟩) (⟨i', s'⟩ | ⟨j', x'⟩) h
  · obtain ⟨h1, h2⟩ := Γ.cell_inj (.inl i) (.inl i') s s' s.2 s'.2 h
    rw [Sum.inl.inj h1, Subtype.ext h2]
  · obtain ⟨t', ht', rfl⟩ := AddCircle.eq_coe_Ico x'
    exact absurd (Γ.cell_inj (.inl i) (.inr j') s t' s.2 ht' h).1 Sum.inl_ne_inr
  · obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    exact absurd (Γ.cell_inj (.inr j) (.inl i') t s' ht s'.2 h).1 Sum.inr_ne_inl
  · obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨t', ht', rfl⟩ := AddCircle.eq_coe_Ico x'
    obtain ⟨h1, rfl⟩ := Γ.cell_inj (.inr j) (.inr j') t t' ht ht' h
    rw [Sum.inr.inj h1]

theorem pieces_notMem (p : (Fin Γ.nE × Ioo (0 : ℝ) 1) ⊕ (Fin Γ.nC × UnitAddCircle)) :
    pieces Γ p ∉ Γ.V := by
  rcases p with ⟨i, s⟩ | ⟨j, x⟩
  · exact fun h ↦ Γ.cell_notMem (.inl i) s s.2 (.inl h)
  · obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    exact fun h ↦ Γ.cell_notMem (.inr j) t ht (.inl h)

theorem range_pieces : range (pieces Γ) = Γ.support \ Γ.V := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨.inr (mem_iUnion.2 ?_), pieces_notMem Γ p⟩
    rcases p with ⟨i, s⟩ | ⟨j, x⟩
    · exact ⟨.inl i, s, Ioo_subset_Icc_self s.2, rfl⟩
    · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico x
      exact ⟨.inr j, t, mem_univ t, rfl⟩
  · rintro ⟨h | h, hV⟩
    · exact absurd h hV
    · obtain ⟨i | j, s, hs, rfl⟩ := mem_iUnion.1 h
      · refine ⟨.inl (i, ⟨s, lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩), rfl⟩
        · rintro rfl
          exact hV (Γ.edge_end_mem i false)
        · rintro rfl
          exact hV (Γ.edge_end_mem i true)
      · exact ⟨.inr (j, s), rfl⟩

/-- The image of a closed set of parameters is what a closed set leaves outside the vertices. -/
theorem exists_isClosed_image_pieces [T2Space M]
    {C : Set ((Fin Γ.nE × Ioo (0 : ℝ) 1) ⊕ (Fin Γ.nC × UnitAddCircle))} (hC : IsClosed C) :
    ∃ K : Set M, IsClosed K ∧ pieces Γ '' C = K \ Γ.V := by
  let A (i : Fin Γ.nE) : Set (Ioo (0 : ℝ) 1) := {s | .inl (i, s) ∈ C}
  let B (j : Fin Γ.nC) : Set UnitAddCircle := {x | .inr (j, x) ∈ C}
  have hA i : IsClosed (A i) := hC.preimage (continuous_inl.comp (Continuous.prodMk_right i))
  have hB j : IsClosed (B j) := hC.preimage (continuous_inr.comp (Continuous.prodMk_right j))
  refine ⟨(⋃ i, Γ.edge i '' (Icc 0 1 ∩ closure (Subtype.val '' A i))) ∪
    ⋃ j, (Γ.periodic_loop j).lift '' B j,
    (isClosed_iUnion_of_finite fun i ↦ ?_).union (isClosed_iUnion_of_finite fun j ↦ ?_),
    Subset.antisymm ?_ ?_⟩
  · exact ((isCompact_Icc.inter_right isClosed_closure).image_of_continuousOn
      ((Γ.contMDiffOn_edge i).continuousOn.mono inter_subset_left)).isClosed
  · exact ((hB j).isCompact.image (continuous_loop_lift Γ j)).isClosed
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, pieces_notMem Γ p⟩
    rcases p with ⟨i, s⟩ | ⟨j, x⟩
    · exact .inl (mem_iUnion.2 ⟨i, s, ⟨Ioo_subset_Icc_self s.2, subset_closure ⟨s, hp, rfl⟩⟩, rfl⟩)
    · exact .inr (mem_iUnion.2 ⟨j, x, hp, rfl⟩)
  · rintro _ ⟨h | h, hV⟩
    · obtain ⟨i, s, ⟨hs, hsA⟩, rfl⟩ := mem_iUnion.1 h
      have hs' : s ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
        · rintro rfl
          exact hV (Γ.edge_end_mem i false)
        · rintro rfl
          exact hV (Γ.edge_end_mem i true)
      have h' : (⟨s, hs'⟩ : Ioo (0 : ℝ) 1) ∈ closure (A i) := closure_subtype.2 hsA
      rw [(hA i).closure_eq] at h'
      exact ⟨.inl (i, ⟨s, hs'⟩), h', rfl⟩
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inr (j, x), hx, rfl⟩

end ComplementaryLemmas.OpenCells

namespace ManifoldGraph

variable (Γ : ManifoldGraph I M)

open ComplementaryLemmas.OpenCells in
/-- A graph in a Hausdorff manifold, without its vertices, is composed of its edges, as open
intervals, and its loops, as circles. -/
theorem isComposedOfOpenCells_path [T2Space M] :
    IsComposedOfOpenCells (Γ.support \ Γ.V) Γ.path := by
  have hmem p : pieces Γ p ∈ Γ.support \ Γ.V := range_pieces Γ ▸ mem_range_self p
  let F := codRestrict (pieces Γ) (Γ.support \ Γ.V) hmem
  have hF : Function.Bijective F := by
    refine ⟨(pieces_injective Γ).codRestrict hmem, fun y ↦ ?_⟩
    obtain ⟨p, hp⟩ : (y : M) ∈ range (pieces Γ) := by rw [range_pieces]; exact y.2
    exact ⟨p, Subtype.ext hp⟩
  have hcl : IsClosedMap F := fun C hC ↦ by
    obtain ⟨K, hK, hKC⟩ := exists_isClosed_image_pieces Γ hC
    refine isClosed_induced_iff.2 ⟨K, hK, Set.ext fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
    · obtain ⟨p, hp, hpy⟩ : (y : M) ∈ pieces Γ '' C := by rw [hKC]; exact ⟨hy, y.2.2⟩
      exact ⟨p, hp, Subtype.ext hpy⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hKC ▸ mem_image_of_mem _ hp : pieces Γ p ∈ K \ Γ.V).1
  exact ⟨(Equiv.ofBijective F hF).toHomeomorphOfContinuousClosed
    ((continuous_pieces Γ).codRestrict hmem) hcl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem exists_path_inl_eq_of_eqOn (i : Fin Γ.nE) (f : ℝ → M)
    (hf : EqOn f (Γ.edge i) (Icc 0 1)) :
    ∃ (Γ' : ManifoldGraph I M) (i' : Fin Γ'.nE),
      Γ'.V = Γ.V ∧ Γ'.support = Γ.support ∧ Γ'.path (.inl i') = f := by
  set e := Function.update Γ.edge i f with he
  have key : ∀ k, EqOn (e k) (Γ.edge k) (Icc 0 1) := by
    intro k t ht
    by_cases hk : k = i
    · subst hk
      simp [he, hf ht]
    · simp [he, Function.update_of_ne hk]
  have hcell : ∀ c s, s ∈ Sum.elim (fun _ ↦ Ioo 0 1) (fun _ ↦ Ico 0 1) c →
      Sum.elim e Γ.loop c s = Sum.elim Γ.edge Γ.loop c s := by
    rintro (k | j) s hs
    · exact key k (Ioo_subset_Icc_self hs)
    · rfl
  have hend : ∀ p : Fin Γ.nE × Bool,
      e p.1 (if p.2 then 1 else 0) = Γ.edge p.1 (if p.2 then 1 else 0) := fun p ↦
    key p.1 (by cases p.2 <;> simp)
  let Γ' : ManifoldGraph I M :=
    { Γ with
      edge := e
      contMDiffOn_edge := fun k ↦ (Γ.contMDiffOn_edge k).congr (key k)
      mfderivWithin_edge_ne_zero := fun k t ht ↦ by
        rw [mfderivWithin_congr (key k) (key k ht)]
        exact Γ.mfderivWithin_edge_ne_zero k t ht
      edge_end_mem := fun k b ↦ by
        rw [hend (k, b)]
        exact Γ.edge_end_mem k b
      cell_notMem := fun c s hs ↦ by
        rw [hcell c s hs]
        exact Γ.cell_notMem c s hs
      cell_inj := fun c c' s s' hs hs' h ↦
        Γ.cell_inj c c' s s' hs hs' (by rwa [hcell c s hs, hcell c' s' hs'] at h)
      valence_ne_two := fun v hv ↦ by
        simp only [ManifoldGraph.EndsAt, hend]
        exact Γ.valence_ne_two v hv
      valence_ext := fun v hv hb ↦ by
        simp only [ManifoldGraph.EndsAt, hend]
        exact Γ.valence_ext v hv hb }
  refine ⟨Γ', i, rfl, ?_, by simp [Γ', path, he]⟩
  show Γ.V ∪ ⋃ c : Fin Γ.nE ⊕ Fin Γ.nC, Γ'.path c '' Γ.dom c = Γ.V ∪ ⋃ c, Γ.path c '' Γ.dom c
  congr 1
  refine iUnion_congr fun c ↦ ?_
  rcases c with k | j
  · exact EqOn.image_eq (key k)
  · rfl

end ManifoldGraph
