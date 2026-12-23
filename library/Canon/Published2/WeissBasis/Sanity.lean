/-
Tests for Weiss covers and Weiss bases.
-/
import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Canon.Published2.WeissBasis
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for Weiss covers and Weiss bases

The finite unions of members of a basis form a Weiss basis; the intervals of the line form a basis of
its topology, but no Weiss basis; a cover by two half-lines is no Weiss cover.
-/

namespace Published2.WeissBasis.Sanity

open Set TopologicalSpace

universe u

variable {X : Type*} [TopologicalSpace X]

/-- A Weiss cover is a cover. -/
theorem sUnion_eq_of_isWeissCover {𝒱 : Set (Set X)} {U : Set X} (h : IsWeissCover 𝒱 U) :
    ⋃₀ 𝒱 = U := by
  refine subset_antisymm (sUnion_subset fun V hV => (h.1 V hV).2) fun x hx => ?_
  obtain ⟨V, hV, hxV⟩ := h.2 {x} (finite_singleton x) (singleton_subset_iff.2 hx)
  exact ⟨V, hV, singleton_subset_iff.1 hxV⟩

/-- The Weiss covers of an open set by an indexed family of open sets, on which factorization
algebras are glued, are those of this notion. -/
theorem isWeissCover_range_iff {Y : Type u} [TopologicalSpace Y] (U : Opens Y) {ι : Type u}
    (V : ι → Opens Y) :
    IsWeissCover (range fun i => (V i : Set Y)) U ↔ U.IsWeissCover V := by
  constructor
  · intro h
    refine ⟨fun i => (h.1 _ (mem_range_self i)).2, fun s hs => ?_⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h.2 s s.finite_toSet hs
    exact ⟨i, hi⟩
  · intro h
    refine ⟨?_, fun S hS hSU => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨(V i).isOpen, h.1 i⟩
    · obtain ⟨i, hi⟩ := h.2 hS.toFinset (by simpa using hSU)
      exact ⟨V i, mem_range_self i, by simpa using hi⟩

/-- The Weiss covers of the whole space are those of the library. -/
theorem isWeissCover_univ_iff {𝒱 : Set (Set X)} :
    IsWeissCover 𝒱 univ ↔ TopologicalSpace.IsWeissCover 𝒱 := by
  simp only [IsWeissCover, TopologicalSpace.IsWeissCover, subset_univ, and_true, true_imp_iff]
  exact and_congr_right fun _ => ⟨fun h s => h s s.finite_toSet, fun h S hS => by
    simpa using h hS.toFinset⟩

/-- An open set is a Weiss cover of itself. -/
theorem isWeissCover_singleton {U : Set X} (hU : IsOpen U) : IsWeissCover {U} U :=
  ⟨by rintro _ rfl; exact ⟨hU, subset_rfl⟩, fun _ _ hS => ⟨U, rfl, hS⟩⟩

/-- A set with a Weiss cover is open. -/
theorem isOpen_of_isWeissCover {𝒱 : Set (Set X)} {U : Set X} (h : IsWeissCover 𝒱 U) : IsOpen U :=
  sUnion_eq_of_isWeissCover h ▸ isOpen_sUnion fun V hV => (h.1 V hV).1

/-- A failure. No family without members is a Weiss cover, not even of the empty set. -/
theorem not_isWeissCover_empty (U : Set X) : ¬ IsWeissCover ∅ U := fun h => by
  obtain ⟨V, hV, -⟩ := h.2 ∅ finite_empty (empty_subset U)
  exact hV

/-- A failure. Two half-lines cover the real line, but no half-line contains both `-1` and `1`. -/
theorem not_isWeissCover_halfLines :
    ¬ IsWeissCover {Iio (1 : ℝ), Ioi (-1 : ℝ)} univ := by
  intro h
  obtain ⟨V, rfl | rfl, hV⟩ := h.2 {-1, 1} (by simp) (subset_univ _)
  · exact lt_irrefl (1 : ℝ) (hV (by simp))
  · exact lt_irrefl (-1 : ℝ) (hV (by simp))

/-- A basis for the Weiss topology is a basis of the topology. -/
theorem isTopologicalBasis_of_isWeissBasis {𝔅 : Set (Set X)} (h : IsWeissBasis 𝔅) :
    IsTopologicalBasis 𝔅 := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun V hV => ?_) fun x U hx hU => ?_
  · exact ((h univ isOpen_univ).1 V ⟨hV, subset_univ V⟩).1
  · obtain ⟨V, ⟨hV, hVU⟩, hxV⟩ := (h U hU).2 {x} (finite_singleton x) (singleton_subset_iff.2 hx)
    exact ⟨V, hV, singleton_subset_iff.1 hxV, hVU⟩

/-- Every finite set of points of an open set lies in a member of a Weiss basis inside that open
set, and this with openness of the members is all that is asked. -/
theorem isWeissBasis_iff {𝔅 : Set (Set X)} : IsWeissBasis 𝔅 ↔ (∀ V ∈ 𝔅, IsOpen V) ∧
    ∀ (U S : Set X), IsOpen U → S.Finite → S ⊆ U → ∃ V ∈ 𝔅, S ⊆ V ∧ V ⊆ U := by
  constructor
  · refine fun h => ⟨fun V hV => ((h univ isOpen_univ).1 V ⟨hV, subset_univ V⟩).1, ?_⟩
    intro U S hU hS hSU
    obtain ⟨V, ⟨hV, hVU⟩, hSV⟩ := (h U hU).2 S hS hSU
    exact ⟨V, hV, hSV, hVU⟩
  · refine fun h U hU => ⟨fun V hV => ⟨h.1 V hV.1, hV.2⟩, fun S hS hSU => ?_⟩
    obtain ⟨V, hV, hSV, hVU⟩ := h.2 U S hU hS hSU
    exact ⟨V, ⟨hV, hVU⟩, hSV⟩

/-- An example. The unions of finitely many members of a basis of the topology form a basis for the
Weiss topology; for a manifold and its discs these are the finite unions of discs. -/
theorem isWeissBasis_finiteUnions {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    IsWeissBasis {V | ∃ F : Set (Set X), F.Finite ∧ F ⊆ B ∧ V = ⋃₀ F} := by
  refine isWeissBasis_iff.2 ⟨?_, fun U S hU hS hSU => ?_⟩
  · rintro _ ⟨F, -, hFB, rfl⟩
    exact isOpen_sUnion fun V hV => hB.isOpen (hFB hV)
  · have key : ∀ x ∈ S, ∃ V ∈ B, x ∈ V ∧ V ⊆ U := fun x hx =>
      hB.exists_subset_of_mem_open (hSU hx) hU
    choose! V hV hxV hVU using key
    refine ⟨⋃₀ (V '' S), ⟨V '' S, hS.image V, ?_, rfl⟩, fun x hx => ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hV x hx
    · exact ⟨V x, mem_image_of_mem V hx, hxV x hx⟩
    · rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact hVU x hx hy

/-- An example. All open sets form a basis for the Weiss topology. -/
theorem isWeissBasis_isOpen : IsWeissBasis {V : Set X | IsOpen V} :=
  isWeissBasis_iff.2 ⟨fun _ h => h, fun U _ hU _ hSU => ⟨U, hU, hSU, subset_rfl⟩⟩

/-- A failure. The open intervals form a basis of the topology of the line, but no basis for the
Weiss topology: no interval inside the complement of `0` contains both `-1` and `1`. -/
theorem not_isWeissBasis_intervals : ¬ IsWeissBasis {V : Set ℝ | ∃ a b, V = Ioo a b} := by
  intro h
  obtain ⟨_, ⟨a, b, rfl⟩, hS, hU⟩ := (isWeissBasis_iff.1 h).2 {0}ᶜ {-1, 1}
    isOpen_compl_singleton (by simp) (by rintro x (rfl | rfl) <;> norm_num)
  have h1 := hS (mem_insert (-1 : ℝ) _)
  have h2 := hS (mem_insert_of_mem (-1 : ℝ) rfl)
  exact hU ⟨h1.1.trans (by norm_num), lt_trans (by norm_num) h2.2⟩ rfl

end Published2.WeissBasis.Sanity
