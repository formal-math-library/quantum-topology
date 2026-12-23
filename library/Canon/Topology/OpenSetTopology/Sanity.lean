import Canon.Topology.OpenSetTopology
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for `OpenSetTopology`
-/

namespace OpenSetTopology

variable {X : Type*}

/-- Two open sets have an open intersection. -/
theorem isOpen_inter (T : OpenSetTopology X) (U V : Set X) (hU : T.IsOpen U) (hV : T.IsOpen V) :
    T.IsOpen (U ∩ V) := by
  have h := T.isOpen_sInter {U, V} (Set.toFinite _)
    (by rintro W (rfl | rfl) <;> assumption)
  rwa [Set.sInter_pair] at h

/-- Two open sets have an open union. -/
theorem isOpen_union (T : OpenSetTopology X) (U V : Set X) (hU : T.IsOpen U) (hV : T.IsOpen V) :
    T.IsOpen (U ∪ V) := by
  have h := T.isOpen_sUnion {U, V} (by rintro W (rfl | rfl) <;> assumption)
  rwa [Set.sUnion_pair] at h

/-- A set is open exactly when each of its points has an open neighbourhood inside it. -/
theorem isOpen_iff_forall_mem (T : OpenSetTopology X) (U : Set X) :
    T.IsOpen U ↔ ∀ x ∈ U, ∃ V, T.IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  refine ⟨fun hU x hx => ⟨U, hU, hx, subset_rfl⟩, fun h => ?_⟩
  have hU : U = ⋃₀ {V | T.IsOpen V ∧ V ⊆ U} := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨V, hV, hxV, hVU⟩ := h x hx
      exact ⟨V, ⟨hV, hVU⟩, hxV⟩
    · rintro ⟨V, ⟨-, hVU⟩, hxV⟩
      exact hVU hxV
  rw [hU]
  exact T.isOpen_sUnion _ fun V hV => hV.1

/-- The structure given by a topology in Mathlib's sense, with the same open sets. -/
def ofTopologicalSpace (t : TopologicalSpace X) : OpenSetTopology X where
  IsOpen := t.IsOpen
  isOpen_sInter S hS h := @Set.Finite.isOpen_sInter X t S hS h
  isOpen_sUnion S h := @_root_.isOpen_sUnion X t S h
  isOpen_empty := @_root_.isOpen_empty X t
  isOpen_univ := @_root_.isOpen_univ X t

/-- The topology in Mathlib's sense given by a structure, with the same open sets. -/
@[reducible] def toTopologicalSpace (T : OpenSetTopology X) : TopologicalSpace X where
  IsOpen := T.IsOpen
  isOpen_univ := T.isOpen_univ
  isOpen_inter := T.isOpen_inter
  isOpen_sUnion := T.isOpen_sUnion

/-- The structures on `X` correspond bijectively to Mathlib's topologies on `X`. -/
def equivTopologicalSpace : OpenSetTopology X ≃ TopologicalSpace X where
  toFun := toTopologicalSpace
  invFun := ofTopologicalSpace
  left_inv T := by cases T; rfl
  right_inv t := by ext U; rfl

/-- The bijection with Mathlib's topologies keeps the open sets. -/
theorem isOpen_equivTopologicalSpace (T : OpenSetTopology X) (U : Set X) :
    (equivTopologicalSpace T).IsOpen U ↔ T.IsOpen U :=
  Iff.rfl

/-- The real line carries a structure in which every interval `(a, b)` is open and the
point `{0}` is not. -/
theorem real_exists :
    ∃ T : OpenSetTopology ℝ, (∀ a b : ℝ, T.IsOpen (Set.Ioo a b)) ∧ ¬ T.IsOpen {0} := by
  refine ⟨ofTopologicalSpace inferInstance, fun a b => isOpen_Ioo, fun h => ?_⟩
  have hopen : _root_.IsOpen ({0} : Set ℝ) := h
  have hmem : (0 : ℝ) ∈ interior ({0} : Set ℝ) := by rw [hopen.interior_eq]; rfl
  rw [interior_singleton] at hmem
  exact hmem

/-- The discrete structure: every subset is open. -/
def discrete (X : Type*) : OpenSetTopology X where
  IsOpen _ := True
  isOpen_sInter _ _ _ := trivial
  isOpen_sUnion _ _ := trivial
  isOpen_empty := trivial
  isOpen_univ := trivial

/-- In the discrete structure every point is open. -/
theorem discrete_isOpen_singleton (x : X) : (discrete X).IsOpen {x} :=
  trivial

/-- The indiscrete structure: only the empty set and the whole set are open. -/
def indiscrete (X : Type*) : OpenSetTopology X where
  IsOpen U := U = ∅ ∨ U = Set.univ
  isOpen_sInter S _ h := by
    by_cases hS : ∅ ∈ S
    · exact Or.inl (Set.subset_empty_iff.mp (Set.sInter_subset_of_mem hS))
    · refine Or.inr (Set.sInter_eq_univ.mpr fun U hU => ?_)
      exact (h U hU).resolve_left fun h0 => hS (h0 ▸ hU)
  isOpen_sUnion S h := by
    by_cases hS : Set.univ ∈ S
    · exact Or.inr (Set.univ_subset_iff.mp (Set.subset_sUnion_of_mem hS))
    · refine Or.inl (Set.sUnion_eq_empty.mpr fun U hU => ?_)
      exact (h U hU).resolve_right fun h1 => hS (h1 ▸ hU)
  isOpen_empty := Or.inl rfl
  isOpen_univ := Or.inr rfl

/-- In the indiscrete structure on the booleans the point `{true}` is not open. -/
theorem indiscrete_not_isOpen_singleton : ¬ (indiscrete Bool).IsOpen {true} := by
  rintro (h | h)
  · exact Set.singleton_ne_empty _ h
  · have h1 : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ _
    exact Bool.false_ne_true h1

/-- The family `∅, {0}, {1}, X` on a three-point set `X` is not the family of open sets of any
structure: it misses the union `{0} ∪ {1}`. -/
theorem not_exists_missing_union :
    ¬ ∃ T : OpenSetTopology (Fin 3),
      ∀ U, T.IsOpen U ↔ U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = Set.univ := by
  rintro ⟨T, hT⟩
  have h01 := T.isOpen_union {0} {1} ((hT _).2 (Or.inr (Or.inl rfl)))
    ((hT _).2 (Or.inr (Or.inr (Or.inl rfl))))
  rcases (hT _).1 h01 with h | h | h | h
  · exact Set.notMem_empty (0 : Fin 3) (h ▸ Or.inl rfl)
  · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Or.inr rfl
    exact absurd h1 (by decide)
  · have h1 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ Or.inl rfl
    exact absurd h1 (by decide)
  · have h1 : (2 : Fin 3) ∈ ({0} ∪ {1} : Set (Fin 3)) := h ▸ Set.mem_univ _
    rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)

/-- The family `∅, {0, 1}, {1, 2}, X` on a three-point set `X` is not the family of open sets
of any structure: it misses the intersection `{1}`. -/
theorem not_exists_missing_inter :
    ¬ ∃ T : OpenSetTopology (Fin 3),
      ∀ U, T.IsOpen U ↔ U = ∅ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = Set.univ := by
  rintro ⟨T, hT⟩
  have h1 := T.isOpen_inter {0, 1} {1, 2} ((hT _).2 (Or.inr (Or.inl rfl)))
    ((hT _).2 (Or.inr (Or.inr (Or.inl rfl))))
  have hmem : (1 : Fin 3) ∈ ({0, 1} ∩ {1, 2} : Set (Fin 3)) := ⟨Or.inr rfl, Or.inl rfl⟩
  have h0 : (0 : Fin 3) ∉ ({0, 1} ∩ {1, 2} : Set (Fin 3)) := by
    rintro ⟨-, h | h⟩ <;> exact absurd h (by decide)
  rcases (hT _).1 h1 with h | h | h | h
  · rw [h] at hmem
    exact Set.notMem_empty _ hmem
  · exact h0 (by rw [h]; exact Or.inl rfl)
  · have h2 : (2 : Fin 3) ∈ ({0, 1} ∩ {1, 2} : Set (Fin 3)) := by rw [h]; exact Or.inr rfl
    rcases h2.1 with h2 | h2 <;> exact absurd h2 (by decide)
  · exact h0 (by rw [h]; exact Set.mem_univ _)

end OpenSetTopology
