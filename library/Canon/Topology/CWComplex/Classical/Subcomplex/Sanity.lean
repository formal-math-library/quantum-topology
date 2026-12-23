import Canon.Topology.CWComplex.Classical.Subcomplex
import Canon.Lemmas.Topology.CWComplex.Interval
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Tests for subcomplexes of a CW complex

A subcomplex is closed, lies in the complex, and is the same thing as the carrier of one of
Mathlib's bundled subcomplexes. The empty set, the complex itself, its skeleta, and unions of two
subcomplexes are subcomplexes. In a Hausdorff space a subcomplex contains the closed cell and the
frontier of each of its cells, and is a CW complex with these cells. For the interval `[-1, 1]`
with its two endpoints and one open cell, the pair of endpoints is a subcomplex, the open interval
is a union of cells that is not closed and so not a subcomplex, and the midpoint is closed but not
a union of cells.
-/

namespace Topology.CWComplex.IsSubcomplex

open Set RelCWComplex

section General

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A subcomplex is closed. -/
theorem isClosed {A : Set X} (h : IsSubcomplex C A) : IsClosed A :=
  h.1

/-- A subcomplex is a subset of the complex. -/
theorem subset {A : Set X} (h : IsSubcomplex C A) : A ⊆ C := by
  obtain ⟨-, I, rfl⟩ := h
  exact iUnion_subset fun n => iUnion_subset fun i => openCell_subset_complex n i.1

/-- A subcomplex is a union of cells, each contained in it. -/
theorem exists_cells {A : Set X} (h : IsSubcomplex C A) :
    ∃ I : ∀ n, Set (cell C n), (∀ n, ∀ i ∈ I n, openCell (C := C) n i ⊆ A) ∧
      ∀ x ∈ A, ∃ n, ∃ i ∈ I n, x ∈ openCell (C := C) n i := by
  obtain ⟨-, I, rfl⟩ := h
  refine ⟨I, fun n i hi x hx => ?_, fun x hx => ?_⟩
  · simp only [mem_iUnion]
    exact ⟨n, ⟨i, hi⟩, hx⟩
  · simp only [mem_iUnion] at hx
    obtain ⟨n, i, hx⟩ := hx
    exact ⟨n, i.1, i.2, hx⟩

/-- A subset is a subcomplex exactly when it is the carrier of one of Mathlib's subcomplexes. -/
theorem iff_exists_subcomplex {A : Set X} :
    IsSubcomplex C A ↔ ∃ E : Subcomplex C, (E : Set X) = A := by
  constructor
  · rintro ⟨hA, I, rfl⟩
    exact ⟨⟨_, I, hA, empty_union _⟩, rfl⟩
  · rintro ⟨E, rfl⟩
    exact ⟨E.closed, E.I, CWComplex.Subcomplex.union.symm⟩

/-- The carrier of one of Mathlib's subcomplexes is a subcomplex. -/
theorem coe_subcomplex (E : Subcomplex C) : IsSubcomplex C (E : Set X) :=
  iff_exists_subcomplex.2 ⟨E, rfl⟩

/-- The empty set is a subcomplex. -/
theorem empty : IsSubcomplex C (∅ : Set X) :=
  ⟨isClosed_empty, fun _ => ∅, by simp⟩

/-- The union of two subcomplexes is a subcomplex. -/
theorem union {A B : Set X} (hA : IsSubcomplex C A) (hB : IsSubcomplex C B) :
    IsSubcomplex C (A ∪ B) := by
  obtain ⟨hA, I, rfl⟩ := hA
  obtain ⟨hB, J, rfl⟩ := hB
  refine ⟨hA.union hB, fun n => I n ∪ J n, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro (⟨n, i, hi, hx⟩ | ⟨n, i, hi, hx⟩)
    · exact ⟨n, i, Or.inl hi, hx⟩
    · exact ⟨n, i, Or.inr hi, hx⟩
  · rintro ⟨n, i, hi | hi, hx⟩
    · exact Or.inl ⟨n, i, hi, hx⟩
    · exact Or.inr ⟨n, i, hi, hx⟩

/-- A subset of the complex that is a union of cells is a subcomplex as soon as it is closed in
the complex: closedness in the ambient space and in the complex agree. -/
theorem of_isClosed_preimage [T2Space X] {A : Set X} (hAC : A ⊆ C)
    (hA : IsClosed ((↑) ⁻¹' A : Set C))
    (I : ∀ n, Set (cell C n)) (hI : A = ⋃ (n : ℕ) (i : I n), openCell (C := C) n i) :
    IsSubcomplex C A := by
  refine ⟨?_, I, hI⟩
  have hC : IsClosed C := RelCWComplex.isClosed (C := C) (D := ∅)
  have h := hC.isClosedEmbedding_subtypeVal.isClosedMap _ hA
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAC] at h

end General

section Hausdorff

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- A CW complex is a subcomplex of itself. -/
theorem complex : IsSubcomplex C C :=
  ⟨RelCWComplex.isClosed (C := C) (D := ∅), fun _ => univ, by
    conv_lhs => rw [← CWComplex.iUnion_openCell_eq_complex (C := C)]
    ext x
    simp⟩

/-- The skeleta of a CW complex are subcomplexes. -/
theorem skeleton (n : ℕ∞) : IsSubcomplex C (CWComplex.skeleton C n : Set X) :=
  coe_subcomplex _

/-- A subcomplex contains the closed cell of each cell that it contains. -/
theorem closedCell_subset {A : Set X} (h : IsSubcomplex C A) {n : ℕ} {i : cell C n}
    (hi : openCell n i ⊆ A) : closedCell n i ⊆ A := by
  rw [← closure_openCell_eq_closedCell]
  exact h.isClosed.closure_subset_iff.2 hi

/-- A subcomplex contains the frontier of each cell that it contains: the attaching map of the
cell has its image in the subcomplex. -/
theorem cellFrontier_subset {A : Set X} (h : IsSubcomplex C A) {n : ℕ} {i : cell C n}
    (hi : openCell n i ⊆ A) : cellFrontier n i ⊆ A :=
  (cellFrontier_subset_closedCell n i).trans (h.closedCell_subset hi)

/-- A subcomplex is a union of closed cells. -/
theorem exists_eq_iUnion_closedCell {A : Set X} (h : IsSubcomplex C A) :
    ∃ I : ∀ n, Set (cell C n), A = ⋃ (n : ℕ) (i : I n), closedCell (C := C) n i := by
  obtain ⟨E, rfl⟩ := iff_exists_subcomplex.1 h
  exact ⟨E.I, (CWComplex.Subcomplex.union_closedCell E).symm⟩

/-- A subcomplex is a CW complex. -/
theorem nonempty_cwComplex {A : Set X} (h : IsSubcomplex C A) : Nonempty (CWComplex A) := by
  obtain ⟨E, rfl⟩ := iff_exists_subcomplex.1 h
  exact ⟨inferInstance⟩

/-- A cell of dimension `0` is a subcomplex. -/
theorem openCell_zero (i : cell C 0) : IsSubcomplex C (openCell 0 i) := by
  refine ⟨?_, fun n => {j | (⟨n, j⟩ : Σ n, cell C n) = ⟨0, i⟩}, ?_⟩
  · rw [openCell_zero_eq_singleton]
    exact isClosed_singleton
  · ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · intro hx
      exact ⟨0, i, rfl, hx⟩
    · rintro ⟨n, j, hj, hx⟩
      have hj' : (⟨n, j⟩ : Σ n, cell C n) = ⟨0, i⟩ := hj
      obtain rfl : n = 0 := congrArg Sigma.fst hj'
      obtain rfl : j = i := eq_of_heq (Sigma.mk.inj hj').2
      exact hx

/-- A single cell is a subcomplex only when its dimension is `0`: the frontier of a cell of
positive dimension is not empty and lies outside the cell. -/
theorem openCell_iff {n : ℕ} (i : cell C n) : IsSubcomplex C (openCell n i) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 : cellFrontier (m + 1) i ⊆ openCell (m + 1) i := h.cellFrontier_subset subset_rfl
    have h2 : Disjoint (CWComplex.skeletonLT C (m + 1 : ℕ) : Set X) (openCell (m + 1) i) :=
      disjoint_skeletonLT_openCell le_rfl
    have h3 : cellFrontier (m + 1) i ⊆ (CWComplex.skeletonLT C (m + 1 : ℕ) : Set X) :=
      cellFrontier_subset_skeletonLT (m + 1) i
    have h4 : (fun _ => 1 : Fin (m + 1) → ℝ) ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
    have h5 : map (C := C) (m + 1) i (fun _ => 1) ∈ cellFrontier (m + 1) i := mem_image_of_mem _ h4
    exact h2.le_bot ⟨h3 h5, h1 h5⟩
  · rintro rfl
    exact openCell_zero i

end Hausdorff

section Interval

attribute [local instance] iccNegOneOne

/-- The two endpoints of the interval `[-1, 1]` form a subcomplex: the union of the two cells of
dimension `0`. -/
theorem endpoints : IsSubcomplex (Icc (-1 : ℝ) 1) ({-1, 1} : Set ℝ) := by
  refine ⟨(Set.toFinite _).isClosed, fun n => Set.ofPred fun _ => n = 0, ?_⟩
  ext x
  simp only [mem_iUnion, Subtype.exists, exists_prop, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, (show IntervalCell 0 from false), rfl, by rw [openCell_Icc_zero]; rfl⟩
    · exact ⟨0, (show IntervalCell 0 from true), rfl, by rw [openCell_Icc_zero]; rfl⟩
  · rintro ⟨n, i, hn, hx⟩
    have hn' : n = 0 := hn
    subst hn'
    rw [openCell_Icc_zero, mem_singleton_iff] at hx
    have hi : ∀ b : Bool, intervalVertex b = -1 ∨ intervalVertex b = 1 := fun b => by
      cases b <;> simp [intervalVertex]
    rw [hx]
    exact hi i

/-- The open interval `(-1, 1)` is a union of cells of `[-1, 1]`, but it is not closed, so it is
not a subcomplex. -/
theorem not_Ioo : ¬ IsSubcomplex (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) :=
  fun h => not_isClosed_Ioo_neg_one_one h.isClosed

/-- The midpoint of the interval `[-1, 1]` is closed, but it is not a union of cells, so it is not
a subcomplex. -/
theorem not_singleton_zero : ¬ IsSubcomplex (Icc (-1 : ℝ) 1) ({0} : Set ℝ) := by
  rintro ⟨-, I, hI⟩
  have h0 : (0 : ℝ) ∈ ⋃ (n : ℕ) (i : I n), openCell (C := Icc (-1 : ℝ) 1) n i := hI ▸ rfl
  simp only [mem_iUnion] at h0
  obtain ⟨n, i, h0⟩ := h0
  have hsub : openCell (C := Icc (-1 : ℝ) 1) n i ⊆ ({0} : Set ℝ) := by
    rw [hI]
    exact subset_iUnion_of_subset n (subset_iUnion (fun j : I n => openCell (C := Icc (-1 : ℝ) 1)
      n j) i)
  rcases n with _ | _ | n
  · rw [openCell_Icc_zero, mem_singleton_iff] at h0
    have hi : ∀ b : Bool, (0 : ℝ) ≠ intervalVertex b := fun b => by
      cases b <;> simp [intervalVertex]
    exact hi _ h0
  · rw [openCell_Icc_one] at hsub
    have h2 : (1 / 2 : ℝ) ∈ ({0} : Set ℝ) := hsub ⟨by norm_num, by norm_num⟩
    norm_num at h2
  · exact (isEmpty_cell_Icc n).false i.1

end Interval

end Topology.CWComplex.IsSubcomplex
