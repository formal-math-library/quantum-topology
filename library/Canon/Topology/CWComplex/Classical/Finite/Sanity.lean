/-
Tests for finite CW spaces.
-/
import Canon.Topology.CWComplex.Classical.Finite
import Canon.Topology.CWComplex.Classical.FinitePair
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.FiniteCompact
import Canon.Lemmas.CWComplex.Prod
import Canon.Lemmas.CWComplex.Sum
import Canon.Lemmas.Topology.CWComplex.Sphere
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for `Topology.FiniteCWSpace`

A finite CW space is a CW space with finitely many cells.  The tests give the source's wording
back (the set of cells is finite), show that among CW spaces the finite ones are exactly the
compact ones, give examples (finite discrete spaces, the circle with two cells, spheres,
products and disjoint unions) and spaces that carry no such structure (an infinite discrete
space, the real line, a convergent sequence with its limit, the Sierpiński space).
-/

namespace Topology.FiniteCWSpaceSanity

open Set Topology

universe u

section Properties

variable (X : Type u) [TopologicalSpace X]

/-- The wording of the source: the set of all cells of a finite CW space is finite. -/
theorem finite_cells [FiniteCWSpace X] : Finite (Σ n, RelCWComplex.cell (univ : Set X) n) :=
  RelCWComplex.finite_cells_of_finite

/-- Nothing more is asked: a CW space underlies a finite CW space exactly when its set of cells
is finite. -/
theorem exists_toCWSpace_eq_iff_finite_cells [c : CWSpace X] :
    (∃ f : FiniteCWSpace X, f.toCWSpace = c) ↔
      Finite (Σ n, RelCWComplex.cell (univ : Set X) n) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact RelCWComplex.finite_cells_of_finite
  · intro h
    exact ⟨@FiniteCWSpace.mk X _ c (RelCWComplex.finite_of_finite_cells h), rfl⟩

/-- A finite CW space has cells in finitely many dimensions only. -/
theorem exists_forall_isEmpty_cell [FiniteCWSpace X] :
    ∃ N, ∀ n, N ≤ n → IsEmpty (RelCWComplex.cell (univ : Set X) n) :=
  Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)))

/-- A finite CW space has finitely many cells in each dimension. -/
theorem finite_cell [FiniteCWSpace X] (n : ℕ) : Finite (RelCWComplex.cell (univ : Set X) n) :=
  RelCWComplex.FiniteType.finite_cell n

/-- A finite CW space is compact: it is a finite union of closed cells. -/
theorem compactSpace [FiniteCWSpace X] : CompactSpace X :=
  CWComplex.compactSpace_of_finite

/-- A finite CW space is a Hausdorff space. -/
theorem t2Space [FiniteCWSpace X] : T2Space X :=
  inferInstance

/-- Among CW spaces the finite ones are exactly the compact ones. -/
theorem exists_toCWSpace_eq_iff_compactSpace [c : CWSpace X] :
    (∃ f : FiniteCWSpace X, f.toCWSpace = c) ↔ CompactSpace X := by
  constructor
  · rintro ⟨f, rfl⟩
    exact compactSpace X
  · intro h
    exact ⟨@FiniteCWSpace.mk X _ c (CWComplex.finite_of_isCompact isCompact_univ), rfl⟩

/-- The pair of the source: for a CW space `X` and a subset `L`, the pair `(X, L)` is a finite CW
pair exactly when the CW structure is that of a finite CW space and `L` is a subcomplex. -/
theorem isFinitePair_univ_iff [c : CWSpace X] (L : Set X) :
    CWComplex.IsFinitePair (univ : Set X) L ↔
      (∃ f : FiniteCWSpace X, f.toCWSpace = c) ∧
        ∃ E : RelCWComplex.Subcomplex (univ : Set X), (E : Set X) = L := by
  refine and_congr_left' ⟨fun h => ⟨@FiniteCWSpace.mk X _ c h, rfl⟩, ?_⟩
  rintro ⟨f, rfl⟩
  exact f.finite

/-- A space that is not compact carries no finite CW structure. -/
theorem isEmpty_of_noncompactSpace [NoncompactSpace X] : IsEmpty (FiniteCWSpace X) :=
  ⟨fun _ => not_compactSpace_iff.2 inferInstance (compactSpace X)⟩

/-- A finite CW space has finitely many isolated points: each of them is a closed cell. -/
theorem finite_setOf_isOpen_singleton [FiniteCWSpace X] :
    {x : X | IsOpen ({x} : Set X)}.Finite := by
  have hfin := finite_cells X
  have hex : ∀ x : X, ∃ c : Σ n, RelCWComplex.cell (univ : Set X) n,
      x ∈ RelCWComplex.closedCell c.1 c.2 := by
    intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
        RelCWComplex.closedCell n j := by
      rw [CWComplex.union]
      exact mem_univ x
    obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hx
    exact ⟨⟨n, j⟩, hj⟩
  choose c hc using hex
  refine Set.Finite.of_finite_image (f := c) (Set.toFinite _) ?_
  intro x hx y hy hxy
  have h1 := CWComplex.closedCell_eq_singleton_of_isOpen hx _ _ (hc x)
  have h2 := CWComplex.closedCell_eq_singleton_of_isOpen hy _ _ (hc y)
  rw [hxy, h2] at h1
  exact (singleton_eq_singleton_iff.1 h1).symm

end Properties

section Discrete

/-- A finite discrete space as a finite CW space: its cells are its points, all of dimension
zero. -/
@[instance_reducible]
noncomputable def ofFiniteDiscrete (Y : Type u) [TopologicalSpace Y] [DiscreteTopology Y]
    [Finite Y] : FiniteCWSpace Y :=
  let _ : CWComplex (univ : Set Y) := CWComplex.ofDiscreteTopology
  have : RelCWComplex.FiniteDimensional (univ : Set Y) :=
    ⟨Filter.eventually_atTop.2 ⟨1, fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (inferInstance : IsEmpty PEmpty)⟩⟩
  have : RelCWComplex.FiniteType (univ : Set Y) :=
    ⟨fun m => by
      cases m with
      | zero => exact (Set.finite_univ (α := Y)).to_subtype
      | succ k => exact (inferInstance : Finite PEmpty.{u + 1})⟩
  have := RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set Y)
  { }

/-- A discrete space carries a finite CW structure exactly when it is a finite set. -/
theorem nonempty_iff_finite_of_discreteTopology (Y : Type u) [TopologicalSpace Y]
    [DiscreteTopology Y] : Nonempty (FiniteCWSpace Y) ↔ Finite Y := by
  constructor
  · rintro ⟨_⟩
    have := compactSpace Y
    exact finite_of_compact_of_discrete
  · intro h
    exact ⟨ofFiniteDiscrete Y⟩

/-- A finite discrete space has a finite CW structure with as many cells as the space has
points. -/
theorem exists_card_cells_of_finite_discrete (Y : Type u) [TopologicalSpace Y]
    [DiscreteTopology Y] [Finite Y] :
    ∃ _ : FiniteCWSpace Y, Nat.card (Σ n, RelCWComplex.cell (univ : Set Y) n) = Nat.card Y := by
  refine ⟨ofFiniteDiscrete Y, ?_⟩
  have e : (Σ n, RelCWComplex.cell (univ : Set Y) n) ≃ Y :=
    { toFun := fun c => match c with
        | ⟨0, i⟩ => (i : (univ : Set Y)).1
        | ⟨_ + 1, i⟩ => PEmpty.elim i
      invFun := fun y => ⟨0, ⟨y, mem_univ _⟩⟩
      left_inv := by
        rintro ⟨_ | n, i⟩
        · rfl
        · exact PEmpty.elim i
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- The empty space has a finite CW structure, with no cells. -/
theorem exists_isEmpty_cells_pempty :
    ∃ _ : FiniteCWSpace PEmpty.{u + 1},
      IsEmpty (Σ n, RelCWComplex.cell (univ : Set PEmpty.{u + 1}) n) := by
  refine ⟨ofFiniteDiscrete PEmpty, ⟨?_⟩⟩
  rintro ⟨_ | n, i⟩
  · exact PEmpty.elim (i : (univ : Set PEmpty.{u + 1})).1
  · exact PEmpty.elim i

/-- The natural numbers with the discrete topology are a CW space, with infinitely many cells
of dimension zero, and carry no finite CW structure. -/
theorem isEmpty_nat : Nonempty (CWSpace ℕ) ∧ IsEmpty (FiniteCWSpace ℕ) :=
  ⟨⟨{ toCWComplex := CWComplex.ofDiscreteTopology }⟩,
    ⟨fun f => by
      have := (nonempty_iff_finite_of_discreteTopology ℕ).1 ⟨f⟩
      exact not_finite ℕ⟩⟩

end Discrete

section Examples

/-- The circle `ℝ / ℤ` is a finite CW space with exactly two cells, one vertex and one edge. -/
theorem exists_card_cells_circle :
    ∃ _ : FiniteCWSpace UnitAddCircle,
      Nat.card (RelCWComplex.cell (univ : Set UnitAddCircle) 0) = 1 ∧
      Nat.card (RelCWComplex.cell (univ : Set UnitAddCircle) 1) = 1 ∧
      ∀ n, IsEmpty (RelCWComplex.cell (univ : Set UnitAddCircle) (n + 2)) :=
  ⟨@FiniteCWSpace.mk _ _ (@CWSpace.mk _ _ inferInstance UnitAddCircle.cwComplex)
      UnitAddCircle.finite_cwComplex,
    Nat.card_unique (α := Unit), Nat.card_unique (α := Unit),
    fun _ => (inferInstance : IsEmpty Empty)⟩

/-- The sphere `Sⁿ`, as the one-point compactification of `ℝⁿ`, is a finite CW space. -/
theorem nonempty_onePoint (n : ℕ) : Nonempty (FiniteCWSpace (OnePoint (Fin n → ℝ))) :=
  ⟨@FiniteCWSpace.mk _ _ (@CWSpace.mk _ _ inferInstance (OnePoint.cwComplex n))
    (@CWComplex.finite_of_isCompact _ _ _ (OnePoint.cwComplex n) _ isCompact_univ)⟩

/-- The unit sphere of `ℝⁿ⁺¹` is a finite CW space. -/
theorem nonempty_sphere (n : ℕ) :
    Nonempty (FiniteCWSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  obtain ⟨c⟩ := EuclideanSpace.nonempty_cwComplex_sphere n
  exact ⟨@FiniteCWSpace.mk _ _ (@CWSpace.mk _ _ inferInstance c)
    (@CWComplex.finite_of_isCompact _ _ _ c _ isCompact_univ)⟩

/-- The product of two finite CW spaces is a finite CW space. -/
theorem nonempty_prod (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [FiniteCWSpace X]
    [FiniteCWSpace Y] : Nonempty (FiniteCWSpace (X × Y)) :=
  ⟨@FiniteCWSpace.mk _ _ (@CWSpace.mk _ _ inferInstance (CWComplex.prod X Y))
    CWComplex.finite_prod⟩

/-- The torus is a finite CW space. -/
theorem nonempty_torus : Nonempty (FiniteCWSpace (UnitAddCircle × UnitAddCircle)) := by
  obtain ⟨_, -⟩ := exists_card_cells_circle
  exact nonempty_prod UnitAddCircle UnitAddCircle

/-- The disjoint union of two finite CW spaces is a finite CW space. -/
theorem nonempty_sum (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [FiniteCWSpace X]
    [FiniteCWSpace Y] : Nonempty (FiniteCWSpace (X ⊕ Y)) :=
  ⟨@FiniteCWSpace.mk _ _ (@CWSpace.mk _ _ inferInstance CWComplex.sum) CWComplex.finite_sum⟩

end Examples

section NonExamples

/-- The real line carries no finite CW structure: it is not compact. -/
theorem isEmpty_real : IsEmpty (FiniteCWSpace ℝ) :=
  isEmpty_of_noncompactSpace ℝ

/-- A convergent sequence with its limit, the one-point compactification of the discrete space
`ℕ`, is compact and Hausdorff but carries no finite CW structure: it has infinitely many
isolated points. -/
theorem isEmpty_onePoint_nat :
    CompactSpace (OnePoint ℕ) ∧ T2Space (OnePoint ℕ) ∧
      IsEmpty (FiniteCWSpace (OnePoint ℕ)) := by
  refine ⟨inferInstance, inferInstance, ⟨fun f => ?_⟩⟩
  have hfin := finite_setOf_isOpen_singleton (OnePoint ℕ)
  have hsub : range ((↑) : ℕ → OnePoint ℕ) ⊆
      {x : OnePoint ℕ | IsOpen ({x} : Set (OnePoint ℕ))} := by
    rintro _ ⟨n, rfl⟩
    have : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) = (↑) '' ({n} : Set ℕ) := by
      rw [image_singleton]
    rw [mem_ofPred_eq, this]
    exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
  exact (infinite_range_of_injective OnePoint.coe_injective) (hfin.subset hsub)

/-- The Sierpiński space, two points of which exactly one is closed, carries no finite CW
structure: its two points would do as cells of dimension zero, but it is not a Hausdorff space. -/
theorem isEmpty_sierpinski : IsEmpty (FiniteCWSpace Prop) := by
  refine ⟨fun f => ?_⟩
  have hop : IsOpen ({True}ᶜ : Set Prop) := (isClosed_singleton (x := True)).isOpen_compl
  have hmem : ({True}ᶜ : Set Prop) ∈ nhds False := hop.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  have hT : True ∈ ({True}ᶜ : Set Prop) := hmem ▸ mem_univ _
  exact hT rfl

end NonExamples

end Topology.FiniteCWSpaceSanity
