import Canon.Topology.CWComplex.Classical.FinitePair
import Canon.Topology.CWComplex.Classical.IsFinite
import Canon.Topology.CWComplex.Classical.Subcomplex
import Canon.Lemmas.Topology.CWComplex.IntervalFinite
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Tests for finite CW pairs

A pair `(K, L)` is a finite CW pair exactly when `K` has finitely many cells and `L` is a closed
union of cells of `K`; this is the conjunction of the library's `Topology.CWComplex.IsFinite` and
`Topology.CWComplex.IsSubcomplex`. In a finite CW pair both sets are compact, `L` is a union of
finitely many cells, and in a Hausdorff space `L` is itself a finite CW complex. A finite CW
complex has only finitely many subcomplexes, among them the empty set, the complex itself, its
skeleta and its cells of dimension `0`.

Examples: the interval `[-1, 1]` with its two endpoints, the pair `(D¹, S⁰)`; the interval has
exactly five subcomplexes. A discrete space with any subset is a finite CW pair exactly when
the space is finite.

Non-examples: the open interval in `[-1, 1]` is a union of cells that is not closed; the midpoint
is closed but not a union of cells; the natural numbers have infinitely many cells; the real
line with any decomposition into cells is not compact.
-/

namespace Topology.CWComplex

open Set RelCWComplex

section General

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} [CWComplex K] {L : Set X}

/-- A pair is a finite CW pair exactly when the complex has finitely many cells and the subset
is closed and a union of open cells. -/
theorem isFinitePair_iff_finite_cells :
    IsFinitePair K L ↔ _root_.Finite (Σ n, cell K n) ∧ IsClosed L ∧
      ∃ I : ∀ n, Set (cell K n), L = ⋃ (n : ℕ) (i : I n), openCell (C := K) n i := by
  constructor
  · rintro ⟨hK, E, rfl⟩
    exact ⟨RelCWComplex.finite_cells_of_finite, E.closed, E.I, CWComplex.Subcomplex.union.symm⟩
  · rintro ⟨hK, hL, I, rfl⟩
    exact ⟨RelCWComplex.finite_of_finite_cells hK, ⟨_, I, hL, empty_union _⟩, rfl⟩

/-- A pair is a finite CW pair exactly when the complex is a finite CW complex and the subset is
a subcomplex, in the sense of the library's two notions. -/
theorem isFinitePair_iff_isFinite_and_isSubcomplex :
    IsFinitePair K L ↔ IsFinite K ∧ IsSubcomplex K L :=
  isFinitePair_iff_finite_cells

/-- The subcomplex of a finite CW pair is closed. -/
theorem IsFinitePair.isClosed (h : IsFinitePair K L) : IsClosed L :=
  (isFinitePair_iff_finite_cells.1 h).2.1

/-- The subcomplex of a finite CW pair is a subset of the complex. -/
theorem IsFinitePair.subset (h : IsFinitePair K L) : L ⊆ K := by
  obtain ⟨-, E, rfl⟩ := h
  exact E.subset_complex

/-- The complex of a finite CW pair is compact. -/
theorem IsFinitePair.isCompact_complex (h : IsFinitePair K L) : IsCompact K := by
  have hfin : _root_.Finite (Σ n, cell K n) := (isFinitePair_iff_finite_cells.1 h).1
  have hK : K = ⋃ p : Σ n, cell K n, closedCell p.1 p.2 := by
    rw [iUnion_sigma]
    exact (CWComplex.union (C := K)).symm
  rw [hK]
  exact isCompact_iUnion fun p => isCompact_closedCell

/-- The subcomplex of a finite CW pair is compact. -/
theorem IsFinitePair.isCompact (h : IsFinitePair K L) : IsCompact L :=
  h.isCompact_complex.of_isClosed_subset h.isClosed h.subset

/-- The subcomplex of a finite CW pair is the union of finitely many cells of the complex. -/
theorem IsFinitePair.exists_finite_cells (h : IsFinitePair K L) :
    ∃ s : Set (Σ n, cell K n), s.Finite ∧ L = ⋃ p ∈ s, openCell (C := K) p.1 p.2 := by
  obtain ⟨hfin, -, I, rfl⟩ := isFinitePair_iff_finite_cells.1 h
  refine ⟨{p | p.2 ∈ I p.1}, toFinite _, ?_⟩
  ext x
  simp only [mem_iUnion, Subtype.exists, exists_prop, mem_ofPred_eq, Sigma.exists]

/-- A closed union of cells of a finite CW complex is the subcomplex of a finite CW pair. -/
theorem isFinitePair_iUnion_openCell [RelCWComplex.Finite K] (I : ∀ n, Set (cell K n))
    (h : IsClosed (⋃ (n : ℕ) (i : I n), openCell (C := K) n i)) :
    IsFinitePair K (⋃ (n : ℕ) (i : I n), openCell (C := K) n i) :=
  ⟨inferInstance, ⟨_, I, h, empty_union _⟩, rfl⟩

/-- The empty set is a subcomplex: `(K, ∅)` is a finite CW pair exactly when `K` is a finite CW
complex. -/
theorem isFinitePair_empty_iff : IsFinitePair K ∅ ↔ RelCWComplex.Finite K :=
  ⟨fun h => h.1, fun h => ⟨h, ⟨∅, fun _ => ∅, isClosed_empty, by simp⟩, rfl⟩⟩

/-- The union of two subcomplexes is a subcomplex. -/
theorem IsFinitePair.union {L' : Set X} (h : IsFinitePair K L) (h' : IsFinitePair K L') :
    IsFinitePair K (L ∪ L') := by
  obtain ⟨hfin, hL, I, rfl⟩ := isFinitePair_iff_finite_cells.1 h
  obtain ⟨-, hL', J, rfl⟩ := isFinitePair_iff_finite_cells.1 h'
  refine isFinitePair_iff_finite_cells.2 ⟨hfin, hL.union hL', fun n => I n ∪ J n, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro (⟨n, i, hi, hx⟩ | ⟨n, i, hi, hx⟩)
    · exact ⟨n, i, Or.inl hi, hx⟩
    · exact ⟨n, i, Or.inr hi, hx⟩
  · rintro ⟨n, i, hi | hi, hx⟩
    · exact Or.inl ⟨n, i, hi, hx⟩
    · exact Or.inr ⟨n, i, hi, hx⟩

/-- A finite CW complex has only finitely many subcomplexes. -/
theorem finite_setOf_isFinitePair [RelCWComplex.Finite K] :
    {L : Set X | IsFinitePair K L}.Finite := by
  have hfin : _root_.Finite (Σ n, cell K n) := RelCWComplex.finite_cells_of_finite
  refine (finite_range fun s : Set (Σ n, cell K n) =>
    ⋃ p ∈ s, openCell (C := K) p.1 p.2).subset ?_
  intro L hL
  obtain ⟨s, -, rfl⟩ := hL.exists_finite_cells
  exact ⟨s, rfl⟩

end General

section Hausdorff

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} [CWComplex K] {L : Set X}

/-- The complex is a subcomplex of itself: `(K, K)` is a finite CW pair exactly when `K` is a
finite CW complex. -/
theorem isFinitePair_self_iff : IsFinitePair K K ↔ RelCWComplex.Finite K :=
  ⟨fun h => h.1, fun h => ⟨h, CWComplex.skeleton K ⊤, RelCWComplex.skeleton_top⟩⟩

/-- The skeleta of the complex of a finite CW pair are subcomplexes. -/
theorem IsFinitePair.skeleton (h : IsFinitePair K L) (n : ℕ∞) :
    IsFinitePair K (CWComplex.skeleton K n : Set X) :=
  ⟨h.1, CWComplex.skeleton K n, rfl⟩

/-- The subcomplex of a finite CW pair is itself a finite CW complex. -/
theorem IsFinitePair.exists_finite_cwComplex (h : IsFinitePair K L) :
    ∃ _ : CWComplex L, RelCWComplex.Finite L := by
  obtain ⟨hfin, E, rfl⟩ := h
  exact ⟨inferInstance, inferInstance⟩

/-- The subcomplex of a finite CW pair contains the closed cell of each cell that it contains. -/
theorem IsFinitePair.closedCell_subset (h : IsFinitePair K L) {n : ℕ} {i : cell K n}
    (hi : openCell n i ⊆ L) : closedCell n i ⊆ L := by
  rw [← closure_openCell_eq_closedCell]
  exact h.isClosed.closure_subset_iff.2 hi

/-- A cell of dimension `0` of a finite CW complex is a subcomplex. -/
theorem isFinitePair_openCell_zero [RelCWComplex.Finite K] (i : cell K 0) :
    IsFinitePair K (openCell 0 i) := by
  have h : openCell (C := K) 0 i =
      ⋃ (n : ℕ) (j : {j : cell K n | (⟨n, j⟩ : Σ n, cell K n) = ⟨0, i⟩}),
        openCell (C := K) n j := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop, mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨0, i, rfl, hx⟩
    · rintro ⟨n, j, hj, hx⟩
      obtain rfl : n = 0 := congrArg Sigma.fst hj
      obtain rfl : j = i := eq_of_heq (Sigma.mk.inj hj).2
      exact hx
  rw [h]
  refine isFinitePair_iUnion_openCell _ ?_
  rw [← h, openCell_zero_eq_singleton]
  exact isClosed_singleton

/-- A single cell is the subcomplex of a finite CW pair only when its dimension is `0`: the
frontier of a cell of positive dimension is not empty and lies outside the cell. -/
theorem isFinitePair_openCell_iff [RelCWComplex.Finite K] {n : ℕ} (i : cell K n) :
    IsFinitePair K (openCell n i) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 : cellFrontier (m + 1) i ⊆ openCell (m + 1) i :=
      (cellFrontier_subset_closedCell _ i).trans (h.closedCell_subset subset_rfl)
    have h2 : Disjoint (CWComplex.skeletonLT K (m + 1 : ℕ) : Set X) (openCell (m + 1) i) :=
      disjoint_skeletonLT_openCell le_rfl
    have h3 : cellFrontier (m + 1) i ⊆ (CWComplex.skeletonLT K (m + 1 : ℕ) : Set X) :=
      cellFrontier_subset_skeletonLT (m + 1) i
    have h4 : (fun _ => 1 : Fin (m + 1) → ℝ) ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
    have h5 : map (C := K) (m + 1) i (fun _ => 1) ∈ cellFrontier (m + 1) i :=
      mem_image_of_mem _ h4
    exact h2.le_bot ⟨h3 h5, h1 h5⟩
  · rintro rfl
    exact isFinitePair_openCell_zero i

end Hausdorff

section Discrete

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- A discrete space, with its points as the cells, and any subset of it form a finite CW pair
exactly when the space has finitely many points. -/
theorem isFinitePair_univ_iff_finite (L : Set X) :
    IsFinitePair (univ : Set X) L ↔ _root_.Finite X := by
  constructor
  · intro h
    have h0 : _root_.Finite (cell (univ : Set X) 0) := h.1.finite_cell 0
    exact (Equiv.finite_iff (Equiv.Set.univ X)).1 h0
  · intro h
    have hfin : RelCWComplex.Finite (univ : Set X) :=
      { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn => by
          cases n with
          | zero => omega
          | succ k =>
            change IsEmpty PEmpty
            infer_instance⟩
        finite_cell := fun n => by
          cases n with
          | zero => exact (Equiv.finite_iff (Equiv.Set.univ X)).2 h
          | succ k =>
            change _root_.Finite PEmpty
            infer_instance }
    have hL : L = ⋃ (n : ℕ) (i : {i : cell (univ : Set X) n | openCell n i ⊆ L}),
        openCell (C := (univ : Set X)) n i := by
      ext x
      simp only [mem_iUnion, Subtype.exists, exists_prop, mem_ofPred_eq]
      constructor
      · intro hx
        have hx' : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
          rw [CWComplex.iUnion_openCell_eq_complex]
          exact mem_univ x
        simp only [mem_iUnion] at hx'
        obtain ⟨n, i, hxi⟩ := hx'
        refine ⟨n, i, ?_, hxi⟩
        rcases n with _ | n
        · rw [openCell_zero_eq_singleton] at hxi ⊢
          rw [mem_singleton_iff] at hxi
          rw [singleton_subset_iff, ← hxi]
          exact hx
        · exact PEmpty.elim i
      · rintro ⟨n, i, hi, hx⟩
        exact hi hx
    rw [hL]
    exact isFinitePair_iUnion_openCell _ (isClosed_discrete _)

/-- The two-point discrete space with any subset is a finite CW pair. -/
theorem isFinitePair_univ_bool (L : Set Bool) : IsFinitePair (univ : Set Bool) L :=
  (isFinitePair_univ_iff_finite L).2 inferInstance

/-- The natural numbers with the discrete topology, a CW complex with a cell of dimension `0`
for every number, do not form a finite CW pair with any subset. -/
theorem not_isFinitePair_univ_nat (L : Set ℕ) : ¬ IsFinitePair (univ : Set ℕ) L := fun h =>
  haveI : _root_.Finite ℕ := (isFinitePair_univ_iff_finite L).1 h
  not_finite ℕ

end Discrete

section Interval

attribute [local instance] iccNegOneOne

/-- The interval `[-1, 1]` with its two endpoints is a finite CW pair: the pair `(D¹, S⁰)`. -/
theorem isFinitePair_Icc_endpoints : IsFinitePair (Icc (-1 : ℝ) 1) ({-1, 1} : Set ℝ) := by
  have h := (isFinitePair_self_iff.2 finite_iccNegOneOne).skeleton 0
  have h0 : (CWComplex.skeleton (Icc (-1 : ℝ) 1) 0 : Set ℝ) = {-1, 1} := by
    ext x
    rw [SetLike.mem_coe, CWComplex.mem_skeleton_iff]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, i, hx⟩
      have hn0 : n = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hn
      subst hn0
      rcases mem_openCell_Icc hx with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (by norm_num)
    · rintro (rfl | rfl)
      · exact ⟨0, le_rfl, (show IntervalCell 0 from false), by rw [openCell_Icc_zero]; rfl⟩
      · exact ⟨0, le_rfl, (show IntervalCell 0 from true), by rw [openCell_Icc_zero]; rfl⟩
  rwa [h0] at h

/-- The interval `[-1, 1]` has exactly five subcomplexes: the empty set, each endpoint, the two
endpoints, and the whole interval. -/
theorem isFinitePair_Icc_iff (L : Set ℝ) :
    IsFinitePair (Icc (-1 : ℝ) 1) L ↔
      L = ∅ ∨ L = {-1} ∨ L = {1} ∨ L = {-1, 1} ∨ L = Icc (-1) 1 := by
  have hfin := finite_iccNegOneOne
  constructor
  · intro h
    obtain ⟨-, hL, I, hI⟩ := isFinitePair_iff_finite_cells.1 h
    by_cases h1 : ∃ i, i ∈ I 1
    · obtain ⟨i, hi⟩ := h1
      have hsub : Ioo (-1 : ℝ) 1 ⊆ L := by
        rw [hI, ← openCell_Icc_one i]
        exact subset_iUnion_of_subset 1 (subset_iUnion (fun j : I 1 =>
          openCell (C := Icc (-1 : ℝ) 1) 1 j) ⟨i, hi⟩)
      have hcl : Icc (-1 : ℝ) 1 ⊆ L := by
        rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
        exact hL.closure_subset_iff.2 hsub
      exact Or.inr (Or.inr (Or.inr (Or.inr (Subset.antisymm h.subset hcl))))
    · have hsub : L ⊆ {-1, 1} := by
        intro x hx
        rw [hI] at hx
        simp only [mem_iUnion] at hx
        obtain ⟨n, i, hx⟩ := hx
        rcases mem_openCell_Icc hx with ⟨-, h⟩ | ⟨rfl, -⟩
        · exact h
        · exact absurd ⟨i.1, i.2⟩ h1
      by_cases ha : (-1 : ℝ) ∈ L <;> by_cases hb : (1 : ℝ) ∈ L
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Subset.antisymm hsub (by
          rintro x (rfl | rfl)
          exacts [ha, hb])))))
      · refine Or.inr (Or.inl (Subset.antisymm (fun x hx => ?_) (by rintro x rfl; exact ha)))
        rcases hsub hx with rfl | rfl
        · rfl
        · exact absurd hx hb
      · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx => ?_) (by
          rintro x rfl; exact hb))))
        rcases hsub hx with rfl | rfl
        · exact absurd hx ha
        · rfl
      · refine Or.inl (eq_empty_of_forall_notMem fun x hx => ?_)
        rcases hsub hx with rfl | rfl
        · exact ha hx
        · exact hb hx
  · have hv : ∀ b : Bool, IsFinitePair (Icc (-1 : ℝ) 1) {intervalVertex b} := fun b => by
      have h := isFinitePair_openCell_zero (K := Icc (-1 : ℝ) 1) (show IntervalCell 0 from b)
      rwa [openCell_Icc_zero] at h
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact isFinitePair_empty_iff.2 hfin
    · simpa [intervalVertex] using hv false
    · simpa [intervalVertex] using hv true
    · exact isFinitePair_Icc_endpoints
    · exact isFinitePair_self_iff.2 hfin

/-- The open interval `(-1, 1)` is a union of cells of `[-1, 1]`, but it is not closed: it does
not make a finite CW pair with the interval. -/
theorem not_isFinitePair_Icc_Ioo : ¬ IsFinitePair (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) :=
  fun h => not_isClosed_Ioo_neg_one_one h.isClosed

/-- The midpoint of the interval `[-1, 1]` is closed, but it is not a union of cells: it does not
make a finite CW pair with the interval. -/
theorem not_isFinitePair_Icc_singleton_zero :
    ¬ IsFinitePair (Icc (-1 : ℝ) 1) ({0} : Set ℝ) := by
  intro h
  have h0 : ∀ {s : Set ℝ}, ({0} : Set ℝ) = s → (0 : ℝ) ∈ s := fun hs => hs ▸ rfl
  rcases (isFinitePair_Icc_iff _).1 h with h | h | h | h | h
  · exact h0 h
  · have := h0 h
    norm_num at this
  · have := h0 h
    norm_num at this
  · have := h0 h
    norm_num at this
  · have h2 : (1 : ℝ) ∈ ({0} : Set ℝ) := h ▸ ⟨by norm_num, le_rfl⟩
    norm_num at h2

end Interval

section Line

/-- No decomposition of the real line into cells makes a finite CW pair with any subset, since
the line is not compact. -/
theorem not_isFinitePair_univ_real [CWComplex (univ : Set ℝ)] (L : Set ℝ) :
    ¬ IsFinitePair (univ : Set ℝ) L := fun h =>
  noncompact_univ ℝ h.isCompact_complex

end Line

end Topology.CWComplex
