import Mathlib.Data.Nat.Bitwise
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite complexes given by the bit masks of their facets

A facet is a natural number, its vertices being the positions of its binary digits one, so that
the combinatorics of complexes with hundreds of facets can be evaluated by the kernel. The
realisation lives in the space of weight functions on `ℕ`.
-/

noncomputable section

open Set Finset

namespace Canon.FacetComplex

variable {N : ℕ}

/-- The closed cell of a facet: non-negative weights of total one on its vertices below `N`. -/
def cell (N t : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, ¬(i < N ∧ t.testBit i) → x i = 0) ∧ ∑ i ∈ range N, x i = 1}

/-- The realisation of a list of facets: the union of their cells. -/
def realization (N : ℕ) (L : List ℕ) : Set (ℕ → ℝ) :=
  {x | ∃ t ∈ L, x ∈ cell N t}

/-- A point of the realisation of a list lies in the cell of one of the facets. -/
theorem mem_realization {L : List ℕ} {x : ℕ → ℝ} :
    x ∈ realization N L ↔ ∃ t ∈ L, x ∈ cell N t :=
  Iff.rfl

/-- Realisations grow with the list. -/
theorem realization_mono {L L' : List ℕ} (h : L ⊆ L') : realization N L ⊆ realization N L' :=
  fun _ ⟨t, ht, hx⟩ => ⟨t, h ht, hx⟩

/-- Lists with the same members have the same realisation. -/
theorem realization_congr {L L' : List ℕ} (h : ∀ t, t ∈ L ↔ t ∈ L') :
    realization N L = realization N L' :=
  (realization_mono fun _ => (h _).1).antisymm (realization_mono fun _ => (h _).2)

/-- Each member of the second list is a face of the member of the first whose position the table
`W` gives. -/
def coversFaces (L L' W : List ℕ) : Bool :=
  L'.zipIdx.all fun p => decide (W.getD p.2 0 < L.length) &&
    (p.1 &&& L.getD (W.getD p.2 0) 0 == p.1)

/-- A list whose members are faces of those of another has the smaller realisation. -/
theorem realization_subset_of_coversFaces {L L' W : List ℕ} (h : coversFaces L L' W = true) :
    realization N L' ⊆ realization N L := by
  simp only [coversFaces, List.all_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  rintro x ⟨t, ht, hx⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
  obtain ⟨hlt, htu⟩ := h (t, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
  refine ⟨L.getD (W.getD i 0) 0, ?_, hx.1, fun j hj => hx.2.1 j fun hh => hj ⟨hh.1, ?_⟩, hx.2.2⟩
  · rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  · have := congrArg (fun n => n.testBit j) htu
    simp only [Nat.testBit_land, hh.2, Bool.true_and] at this
    exact this

/-- The cells of a list joined to another. -/
theorem realization_append {L L' : List ℕ} :
    realization N (L ++ L') = realization N L ∪ realization N L' := by
  ext x
  simp [realization, List.mem_append, or_and_right, exists_or]

/-- The bound on the vertices does not matter above the digits used. -/
theorem realization_eq_of_le {M : ℕ} (hNM : N ≤ M) {L : List ℕ} (hL : ∀ t ∈ L, t < 2 ^ N) :
    realization N L = realization M L := by
  ext x
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hiff : ∀ i, (i < N ∧ t.testBit i) ↔ (i < M ∧ t.testBit i) := fun i =>
    ⟨fun h => ⟨h.1.trans_le hNM, h.2⟩, fun h => ⟨lt_of_not_ge fun hi => by
      simp [Nat.testBit_lt_two_pow ((hL t ht).trans_le (Nat.pow_le_pow_right two_pos hi))] at h,
      h.2⟩⟩
  simp only [cell, Set.mem_ofPred_eq, hiff]
  refine and_congr_right fun _ => and_congr_right fun hz => ?_
  rw [Finset.sum_subset (Finset.range_subset_range.2 hNM) fun i _ hi => hz i fun h =>
    hi (Finset.mem_range.2 ((hiff i).2 h).1)]

/-- A cell is compact. -/
theorem isCompact_cell (N t : ℕ) : IsCompact (cell N t) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ))
    (b := 1)) ?_ fun x hx i _ => ⟨hx.1 i, ?_⟩
  · rw [show cell N t = (⋂ i, {x | 0 ≤ x i}) ∩ ((⋂ i, ⋂ (_ : ¬(i < N ∧ t.testBit i)),
      {x : ℕ → ℝ | x i = 0}) ∩ {x | ∑ i ∈ Finset.range N, x i = 1}) by ext x; simp [cell]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
  · by_cases hi : i ∈ range N
    · exact hx.2.2 ▸ single_le_sum (fun j _ => hx.1 j) hi
    · rw [hx.2.1 i fun h => hi (Finset.mem_range.2 h.1)]
      exact zero_le_one

/-- The realisation of a list is compact. -/
theorem isCompact_realization (N : ℕ) (L : List ℕ) : IsCompact (realization N L) := by
  have : realization N L = ⋃ t ∈ L.toFinset, cell N t := by
    ext x; simp [realization]
  rw [this]
  exact L.toFinset.finite_toSet.isCompact_biUnion fun t _ => isCompact_cell N t

instance (N : ℕ) (L : List ℕ) : CompactSpace (realization N L) :=
  isCompact_iff_compactSpace.1 (isCompact_realization N L)

/-- The pairing of a point with values at the vertices. -/
def pairing (N : ℕ) (p x : ℕ → ℝ) : ℝ := ∑ i ∈ range N, p i * x i

/-- The pairing is continuous in the point. -/
theorem continuous_pairing (p : ℕ → ℝ) : Continuous (pairing N p) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

end Canon.FacetComplex
