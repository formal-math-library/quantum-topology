import Canon.Topology.CWComplex.Classical.IsFinite
import Canon.Topology.CWComplex.Classical.Finite
import Canon.HT.Witnesses.Topology.CWComplex.Classical.Basic
import Canon.Lemmas.Topology.CWComplex.Interval

/-!
# Tests for finite CW complexes

A CW complex is finite exactly when it is finite in Mathlib's sense: it has finitely many cells
in each dimension and no cells in large dimensions.  Every finite CW complex is compact.

The Hausdorff spaces with a finite CW structure of `Topology.FiniteCWSpace` are finite CW
complexes.

Examples: a discrete space, whose cells are its points, is a finite CW complex exactly when it
has finitely many points, so the two-point space is one; the interval `[-1, 1]` with its two
endpoints and one open cell is one; the circle with one cell of dimension `0` and one of
dimension `1` is one, with exactly two cells.

Non-examples: the natural numbers with the discrete topology have infinitely many cells, all
of dimension `0`; no decomposition of the real line into cells is finite, as the line is not
compact.
-/

namespace Topology.CWComplex

open Set RelCWComplex

section General

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A CW complex is finite exactly when it is finite in Mathlib's sense. -/
theorem isFinite_iff_finite : IsFinite C ↔ RelCWComplex.Finite C :=
  RelCWComplex.finite_iff_finite_cells.symm

/-- A CW complex is finite exactly when it has finitely many cells in each dimension and no
cells of dimension `N` or more, for some `N`. -/
theorem isFinite_iff_forall_finite_and_exists_isEmpty :
    IsFinite C ↔ (∀ n, _root_.Finite (cell C n)) ∧ ∃ N, ∀ n, N ≤ n → IsEmpty (cell C n) := by
  rw [isFinite_iff_finite]
  constructor
  · intro h
    exact ⟨fun n => h.finite_cell n, Filter.eventually_atTop.1 h.eventually_isEmpty_cell⟩
  · rintro ⟨h1, h2⟩
    exact { eventually_isEmpty_cell := Filter.eventually_atTop.2 h2, finite_cell := h1 }

/-- Every finite CW complex is compact. -/
theorem IsFinite.isCompact (h : IsFinite C) : IsCompact C := by
  have hC : C = ⋃ p : Σ n, cell C n, closedCell p.1 p.2 := by
    rw [iUnion_sigma]
    exact (CWComplex.union (C := C)).symm
  rw [hC]
  have : _root_.Finite (Σ n, cell C n) := h
  exact isCompact_iUnion fun p => isCompact_closedCell

/-- A Hausdorff space with a CW structure that is finite in the sense of the class
`Topology.FiniteCWSpace` is a finite CW complex. -/
theorem isFinite_univ_of_finiteCWSpace (X : Type*) [TopologicalSpace X] [FiniteCWSpace X] :
    IsFinite (univ : Set X) :=
  isFinite_iff_finite.2 inferInstance

end General

section Discrete

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- A discrete space, with its points as the cells, is a finite CW complex exactly when it has
finitely many points. -/
theorem isFinite_univ_iff_finite : IsFinite (univ : Set X) ↔ _root_.Finite X := by
  constructor
  · intro h
    have : _root_.Finite (Σ n, cell (univ : Set X) n) := h
    have h0 : _root_.Finite (cell (univ : Set X) 0) :=
      Finite.of_injective (Sigma.mk 0) sigma_mk_injective
    exact (Equiv.finite_iff (Equiv.Set.univ X)).1 h0
  · intro h
    refine isFinite_iff_forall_finite_and_exists_isEmpty.2 ⟨fun n => ?_, 1, fun n hn => ?_⟩
    · cases n with
      | zero => exact (Equiv.finite_iff (Equiv.Set.univ X)).2 h
      | succ k =>
        change _root_.Finite PEmpty
        infer_instance
    · cases n with
      | zero => omega
      | succ k =>
        change IsEmpty PEmpty
        infer_instance

end Discrete

section Examples

/-- The two-point discrete space is a finite CW complex. -/
theorem isFinite_univ_bool : IsFinite (univ : Set Bool) :=
  isFinite_univ_iff_finite.2 inferInstance

/-- The interval `[-1, 1]`, with its two endpoints and one open cell, is a finite CW complex. -/
theorem isFinite_Icc : @IsFinite ℝ _ (Icc (-1 : ℝ) 1) iccNegOneOne := by
  refine (@isFinite_iff_forall_finite_and_exists_isEmpty ℝ _ _ iccNegOneOne).2
    ⟨fun n => ?_, 2, fun n hn => ?_⟩
  · match n with
    | 0 => exact (inferInstance : _root_.Finite Bool)
    | 1 => exact (inferInstance : _root_.Finite Unit)
    | k + 2 =>
      change _root_.Finite PEmpty
      infer_instance
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact isEmpty_cell_Icc k

/-- The cells of the circle with one cell of dimension `0` and one of dimension `1`. -/
noncomputable def circleCellEquivBool :
    (Σ n, @cell Circle _ univ ∅
      (@CWComplex.instRelCWComplex Circle _ univ
        HT.Witnesses.Topology.CWComplex.Classical.Basic.circleCWComplex) n) ≃ Bool where
  toFun p :=
    match p with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
    | ⟨_ + 2, e⟩ => PEmpty.elim e
  invFun b := bif b then ⟨1, ()⟩ else ⟨0, ()⟩
  left_inv := by
    rintro ⟨_ | _ | n, x⟩
    · rfl
    · rfl
    · exact PEmpty.elim x
  right_inv := by
    rintro (_ | _) <;> rfl

/-- The circle, with one cell of dimension `0` and one cell of dimension `1`, is a finite CW
complex; it has exactly two cells. -/
theorem isFinite_circle_and_card :
    @IsFinite Circle _ univ HT.Witnesses.Topology.CWComplex.Classical.Basic.circleCWComplex ∧
      Nat.card (Σ n, @cell Circle _ univ ∅
        (@CWComplex.instRelCWComplex Circle _ univ
          HT.Witnesses.Topology.CWComplex.Classical.Basic.circleCWComplex) n) = 2 :=
  ⟨Finite.of_equiv _ circleCellEquivBool.symm, by
    rw [Nat.card_congr circleCellEquivBool, Nat.card_eq_fintype_card, Fintype.card_bool]⟩

end Examples

section NonExamples

/-- The natural numbers with the discrete topology, a CW complex with a cell of dimension `0`
for every number and no other cells, are not a finite CW complex. -/
theorem not_isFinite_univ_nat : ¬ IsFinite (univ : Set ℕ) := by
  intro h
  have : _root_.Finite ℕ := isFinite_univ_iff_finite.1 h
  exact not_finite ℕ

/-- No decomposition of the real line into cells is finite, since the line is not compact. -/
theorem not_isFinite_univ_real [CWComplex (univ : Set ℝ)] : ¬ IsFinite (univ : Set ℝ) := fun h =>
  noncompact_univ ℝ h.isCompact

end NonExamples

end Topology.CWComplex
