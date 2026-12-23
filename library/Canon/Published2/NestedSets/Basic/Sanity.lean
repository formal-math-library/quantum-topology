/-
Tests for `Canon.Published2.NestedSets.Basic`: nested sets and nested families.
-/
import Canon.Lemmas.Links2.NestedSets.Basic
import Canon.Published2.NestedSets.Basic
import Canon.Published3.GroupTheory.Wall

/-!
# Tests for nested sets

* The walls with two sets as half-spaces cross exactly if the sets are not nested, and the sets are
  nested exactly if one of the first set and its complement is contained in one of the second set and
  its complement.
* The sets `{0, 1}` and `{1, 2}` are nested in a set of three points, but not in one of four points.
* The translates of a set and their complements are the smallest invariant family that contains the
  set and is closed under complements.
* The half-lines of the integers form a nested family under translations, also with two points at
  infinity, which infinitely many of them separate. Each condition is needed: for each of the five
  there is a family that fails just this one.
-/

namespace Published2.NestedSets.Sanity

open Set
open scoped Pointwise

variable {X : Type*}

/-- The walls with two sets as half-spaces cross exactly if the sets are not nested. -/
theorem wallsCross_iff_not_isNested (A B : Set X) :
    Published3.WallsCross A B ↔ ¬IsNested A B := by
  simp only [Published3.WallsCross, IsNested, not_or, nonempty_iff_ne_empty, Set.sdiff_eq,
    compl_union, inter_comm B]

/-- Two sets are nested exactly if one of the first set and its complement is contained in one of
the second set and its complement. -/
theorem isNested_iff_subset (A B : Set X) :
    IsNested A B ↔ A ⊆ B ∨ A ⊆ Bᶜ ∨ Aᶜ ⊆ B ∨ Aᶜ ⊆ Bᶜ :=
  NestedSets.isNested_iff_subset A B

/-- In a set of four points, the sets `{0, 1}` and `{1, 2}` are not nested. -/
theorem not_isNested_four : ¬IsNested ({0, 1} : Set (Fin 4)) {1, 2} :=
  (wallsCross_iff_not_isNested _ _).1 ⟨⟨1, by simp⟩, ⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩⟩

/-- In a set of three points, the sets `{0, 1}` and `{1, 2}` are nested: they cover everything. -/
theorem isNested_three : IsNested ({0, 1} : Set (Fin 3)) {1, 2} := by
  refine Or.inr (Or.inr (Or.inr ?_))
  ext x
  fin_cases x <;> simp

/-- A set and its translates under a group, with their complements, are the smallest family that
contains the set, is invariant and is closed under complements. -/
theorem translates_subset_iff {G : Type*} [Group G] [MulAction G X] {A : Set X} {E : Set (Set X)}
    (h₁ : ∀ (g : G), ∀ B ∈ E, g • B ∈ E) (h₂ : ∀ B ∈ E, Bᶜ ∈ E) : translates G A ⊆ E ↔ A ∈ E := by
  constructor
  · exact fun h => h ⟨1, Or.inl (one_smul G A).symm⟩
  · rintro h _ ⟨g, rfl | rfl⟩
    · exact h₁ g A h
    · exact h₂ _ (h₁ g A h)

/-- The family of the translates of a set and their complements is invariant. -/
theorem smul_mem_translates {G : Type*} [Group G] [MulAction G X] {A B : Set X} (g : G)
    (h : B ∈ translates G A) : g • B ∈ translates G A :=
  NestedSets.smul_mem_translates g h

/-- The family of the translates of a set and their complements is closed under complements. -/
theorem compl_mem_translates {G : Type*} [Group G] [MulAction G X] {A B : Set X}
    (h : B ∈ translates G A) : Bᶜ ∈ translates G A :=
  NestedSets.compl_mem_translates h

/-- The half-lines of the integers are the translates of one of them, with their complements. -/
theorem translates_Iic :
    translates (Multiplicative ℤ) (Iic (0 : ℤ)) = {A | ∃ n, A = Iic n ∨ A = Ioi n} :=
  NestedSets.translates_Iic

/-- The half-lines of the integers form a nested family under translations. -/
theorem isNestedFamily_halfLines :
    IsNestedFamily (Multiplicative ℤ) {A : Set ℤ | ∃ n, A = Iic n ∨ A = Ioi n} :=
  NestedSets.isNestedFamily_halfLines

/-- The subsets with one element of a set with at least two points, and their complements, form a
nested family for every action. -/
theorem isNestedFamily_points {G : Type*} [Group G] [MulAction G X] [Nontrivial X] :
    IsNestedFamily G {A : Set X | ∃ x, A = {x} ∨ A = {x}ᶜ} :=
  NestedSets.isNestedFamily_points

/-- An invariant family of nonempty nested sets and their complements is a nested family if only
finitely many members separate any two points. -/
theorem isNestedFamily_of_separating {G : Type*} [Group G] [MulAction G X] {E : Set (Set X)}
    (h₀ : ∀ A ∈ E, A.Nonempty) (h₁ : ∀ A ∈ E, Aᶜ ∈ E) (h₂ : ∀ (g : G), ∀ A ∈ E, g • A ∈ E)
    (h₃ : ∀ A ∈ E, ∀ B ∈ E, IsNested A B) (h : ∀ x y, {A ∈ E | x ∈ A ∧ y ∉ A}.Finite) :
    IsNestedFamily G E :=
  NestedSets.isNestedFamily_of_separating h₀ h₁ h₂ h₃ h

/-- Infinitely many members may separate two points: the half-lines of the integers with both
infinities form a nested family, and all of them separate the infinities. -/
theorem isNestedFamily_infinities {E : Set (Set (WithBot (WithTop ℤ)))}
    (hE : ∀ A, A ∈ E ↔ ∃ n : ℤ, A = Iic ↑↑n ∨ A = Ioi ↑↑n) :
    IsNestedFamily Unit E ∧ {A ∈ E | ⊥ ∈ A ∧ ⊤ ∉ A}.Infinite := by
  have h₁ (n : ℤ) : ⊥ ∈ Iic ((n : WithTop ℤ) : WithBot (WithTop ℤ)) := by simp
  have h₂ (n : ℤ) : ⊤ ∈ Ioi ((n : WithTop ℤ) : WithBot (WithTop ℤ)) := by
    simp [← WithBot.coe_top]
  refine ⟨⟨fun A hA => ?_, fun A hA => ?_, fun g A hA => ?_, fun A hA B hB => ?_,
    fun A hA B hB => ?_⟩, ?_⟩
  · obtain ⟨n, rfl | rfl⟩ := (hE A).1 hA
    exacts [⟨_, h₁ n⟩, ⟨_, h₂ n⟩]
  · obtain ⟨n, rfl | rfl⟩ := (hE A).1 hA
    exacts [(hE _).2 ⟨n, Or.inr compl_Iic⟩, (hE _).2 ⟨n, Or.inl compl_Ioi⟩]
  · exact (congrArg (· ∈ E) (image_id' A)).mpr hA
  · obtain ⟨a, hA⟩ := (hE A).1 hA
    obtain ⟨b, hB⟩ := (hE B).1 hB
    rw [isNested_iff_subset]
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases le_total a b with h | h <;>
      simp [h]
  · obtain ⟨a, hA⟩ := (hE A).1 hA
    obtain ⟨b, hB⟩ := (hE B).1 hB
    refine (((finite_Icc (min a b) (max a b)).image fun n : ℤ => Iic ↑↑n).union
      ((finite_Icc (min a b) (max a b)).image fun n : ℤ => Ioi ↑↑n)).subset ?_
    rintro C ⟨hC, hAC, hCB⟩
    obtain ⟨n, rfl | rfl⟩ := (hE C).1 hC
    · obtain rfl | rfl := hB
      · obtain rfl | rfl := hA
        · exact Or.inl ⟨n, by simp_all, rfl⟩
        · exact absurd (hAC (h₂ a)) (by simp [← WithBot.coe_top])
      · exact absurd (hCB (h₁ n)) (by simp)
    · obtain rfl | rfl := hA
      · exact absurd (hAC (h₁ a)) (by simp)
      · obtain rfl | rfl := hB
        · exact absurd (hCB (h₂ n)) (by simp [← WithBot.coe_top])
        · exact Or.inr ⟨n, by simp_all, rfl⟩
  · refine ((infinite_univ (α := ℤ)).image
      (f := fun n : ℤ => Iic ((n : WithTop ℤ) : WithBot (WithTop ℤ))) fun a _ b _ h => ?_).mono ?_
    · simpa [Iic_inj] using h
    · rintro _ ⟨n, -, rfl⟩
      exact ⟨(hE _).2 ⟨n, Or.inl rfl⟩, h₁ n, by simp [← WithBot.coe_top]⟩

/-- The empty set and the whole set do not form a nested family: its members are not empty. -/
theorem not_isNestedFamily_empty : ¬IsNestedFamily Unit ({∅, univ} : Set (Set Bool)) := fun h =>
  (h.nonempty ∅ (Or.inl rfl)).elim fun _ => id

/-- One point of two does not form a nested family: the complement is missing. -/
theorem not_isNestedFamily_singleton : ¬IsNestedFamily Unit ({{true}} : Set (Set Bool)) := fun h =>
  ((h.compl_mem {true} rfl).symm.subset rfl) rfl

/-- A half-line of the integers and its complement do not form a nested family for the group of
translations: the translates are missing. -/
theorem not_isNestedFamily_pair :
    ¬IsNestedFamily (Multiplicative ℤ) ({Iic 0, Ioi 0} : Set (Set ℤ)) := fun h => by
  have := h.smul_mem (Multiplicative.ofAdd 1) (Iic 0) (Or.inl rfl)
  rw [smul_Iic] at this
  rcases this with h | h
  · exact absurd (Iic_inj.1 h) (by decide)
  · exact lt_irrefl (0 : ℤ) (h.subset (show (0 : ℤ) ∈ Iic _ by decide))

/-- The subsets of two points of a set of four points do not form a nested family. -/
theorem not_isNestedFamily_pairs (G : Type*) [Group G] [MulAction G (Fin 4)] :
    ¬IsNestedFamily G {A : Set (Fin 4) | A.ncard = 2} := fun h =>
  not_isNested_four (h.isNested _ (ncard_pair (by decide)) _ (ncard_pair (by decide)))

/-- The half-lines of the rational numbers do not form a nested family, as infinitely many of them
lie between two. -/
theorem not_isNestedFamily_rat (G : Type*) [Group G] [MulAction G ℚ] :
    ¬IsNestedFamily G {A : Set ℚ | ∃ q, A = Iic q ∨ A = Ioi q} := fun h => by
  refine (Icc_infinite (zero_lt_one (α := ℚ))).image (f := Iic) (fun a _ b _ => Iic_inj.1)
    ((h.finite_between (Iic 0) ⟨0, Or.inl rfl⟩ (Iic 1) ⟨1, Or.inl rfl⟩).subset ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨q, Or.inl rfl⟩, Iic_subset_Iic.2 hq.1, Iic_subset_Iic.2 hq.2⟩

end Published2.NestedSets.Sanity
