/-
Tests of the basic notation of set theory.
-/
import Canon.SetTheory.BasicNotation
import Mathlib.Tactic.NormNum

/-!
# Tests of the basic set-theoretic notation

The ten components of `Set.basicNotation α β` are written `(Set.basicNotation α β).1`,
`(Set.basicNotation α β).2.1`, …, the last being `(Set.basicNotation α β).2.2.2.2.2.2.2.2.2`.

* Link: each component is the notion of Mathlib: `∅`, `∈`, `⊆`, `⊂`, `∪`, `∩`, `\`, `Set.ncard`
  (which is `Nat.card` of the set), the image `f '' S` and the separation `{x ∈ S | P x}`.
* Properties, stated through the components alone: nothing is a member of the empty set;
  `A ⊆ B` exactly when every member of `A` is a member of `B`, and two sets with the same
  members are equal; `A ⊊ B` exactly when `A ⊆ B` and some member of `B` is not a member of `A`;
  the members of `A ∪ B`, `A ∩ B`, `A \ B`, `{f(x) : x ∈ S}` and `{x ∈ S : P(x)}`;
  `|∅| = 0`, `|{a}| = 1`, `|A ∪ B| + |A ∩ B| = |A| + |B|` for finite sets, a proper subset of a
  finite set has fewer elements, and `|A| = 0` for the infinite set of all integers.
* Examples of the source: for `S = {-2, -1, 0, 1, 2}`, `{x² : x ∈ S} = {0, 1, 4}` and
  `{x ∈ S : x is even} = {-2, 0, 2}`; further `|S| = 5`, `|{x² : x ∈ S}| = 3`, the even elements
  form a proper subset of `S`, the squares do not form a subset of `S`, and `S` without its even
  elements is `{-1, 1}`.
* Values on small sets of natural numbers, each failing for a plausible wrong reading:
  `{0, 1} ⊆ {0, 1}` but not `{0, 1} ⊊ {0, 1}`; `{0, 1} ⊊ {0, 1, 2}` but not
  `{0, 1, 2} ⊊ {0, 1}`; `{0, 1} ∪ {1, 2} = {0, 1, 2}`, `{0, 1} ∩ {1, 2} = {1}`,
  `{0, 1, 2} \ {0, 1} = {2}`, `|{0, 1}| = 2`.
* The relation `Set.IsProperSubset` under its own name: it is the strict inclusion of Mathlib,
  irreflexive and transitive, it excludes the reverse inclusion, a proper subset of a finite set
  has fewer elements, and the values above once more.
-/

namespace BasicNotationSanity

open Set

universe u v

variable {α : Type u} {β : Type v}

/-! ### The components are the notions of Mathlib -/

/-- The first component is the empty set of Mathlib. -/
theorem basicNotation_empty : (basicNotation α β).1 = (∅ : Set α) :=
  rfl

/-- The second component is the membership relation of Mathlib. -/
theorem basicNotation_mem (x : α) (A : Set α) : (basicNotation α β).2.1 x A ↔ x ∈ A :=
  Iff.rfl

/-- The third component is the inclusion of Mathlib. -/
theorem basicNotation_subset (A B : Set α) : (basicNotation α β).2.2.1 A B ↔ A ⊆ B :=
  Iff.rfl

/-- The fourth component is the strict inclusion of Mathlib: `A ⊆ B` and not `B ⊆ A`. -/
theorem basicNotation_ssubset (A B : Set α) : (basicNotation α β).2.2.2.1 A B ↔ A ⊂ B :=
  ⟨fun h => LE.le.ssubset_of_ne h.1 h.2, fun h => ⟨h.subset, h.ne⟩⟩

/-- The fifth component is the union of Mathlib. -/
theorem basicNotation_union (A B : Set α) : (basicNotation α β).2.2.2.2.1 A B = A ∪ B :=
  rfl

/-- The sixth component is the intersection of Mathlib. -/
theorem basicNotation_inter (A B : Set α) : (basicNotation α β).2.2.2.2.2.1 A B = A ∩ B :=
  rfl

/-- The seventh component is the difference of Mathlib. -/
theorem basicNotation_diff (A B : Set α) : (basicNotation α β).2.2.2.2.2.2.1 A B = A \ B :=
  rfl

/-- The eighth component is the cardinality of the set as a type, a natural number, which
Mathlib takes to be `0` for an infinite type. -/
theorem basicNotation_card (A : Set α) : (basicNotation α β).2.2.2.2.2.2.2.1 A = Nat.card A :=
  (Nat.card_coe_set_eq A).symm

/-- The ninth component is the image of Mathlib. -/
theorem basicNotation_image (f : α → β) (S : Set α) :
    (basicNotation α β).2.2.2.2.2.2.2.2.1 f S = f '' S :=
  rfl

/-- The tenth component is the separation of Mathlib. -/
theorem basicNotation_sep (P : α → Prop) (S : Set α) :
    (basicNotation α β).2.2.2.2.2.2.2.2.2 P S = {x ∈ S | P x} :=
  rfl

/-! ### Properties, stated through the components -/

/-- Nothing is a member of the empty set. -/
theorem not_mem_empty (x : α) : ¬ (basicNotation α β).2.1 x (basicNotation α β).1 :=
  fun h => h

/-- `A ⊆ B` exactly when every member of `A` is a member of `B`. -/
theorem subset_iff_forall_mem (A B : Set α) :
    (basicNotation α β).2.2.1 A B ↔
      ∀ x, (basicNotation α β).2.1 x A → (basicNotation α β).2.1 x B :=
  Iff.rfl

/-- Every set is a subset of itself: equality is allowed in `A ⊆ B`. -/
theorem subset_self (A : Set α) : (basicNotation α β).2.2.1 A A :=
  subset_refl A

/-- Two sets each of which is a subset of the other are equal. -/
theorem eq_of_subset_of_subset {A B : Set α} (h₁ : (basicNotation α β).2.2.1 A B)
    (h₂ : (basicNotation α β).2.2.1 B A) : A = B :=
  Subset.antisymm h₁ h₂

/-- The empty set is a subset of every set. -/
theorem empty_subset (A : Set α) : (basicNotation α β).2.2.1 (basicNotation α β).1 A :=
  Set.empty_subset A

/-- `A ⊊ B` exactly when `A ⊆ B` and some member of `B` is not a member of `A`. -/
theorem ssubset_iff_exists_mem (A B : Set α) :
    (basicNotation α β).2.2.2.1 A B ↔
      (basicNotation α β).2.2.1 A B ∧
        ∃ x, (basicNotation α β).2.1 x B ∧ ¬ (basicNotation α β).2.1 x A := by
  rw [basicNotation_ssubset, ssubset_iff_exists]
  exact Iff.rfl

/-- No set is a proper subset of itself. -/
theorem not_ssubset_self (A : Set α) : ¬ (basicNotation α β).2.2.2.1 A A :=
  fun h => h.2 rfl

/-- The empty set is a proper subset of exactly the sets that have a member. -/
theorem empty_ssubset_iff (A : Set α) :
    (basicNotation α β).2.2.2.1 (basicNotation α β).1 A ↔ ∃ x, (basicNotation α β).2.1 x A := by
  rw [basicNotation_ssubset]
  exact Set.empty_ssubset

/-- The members of `A ∪ B` are the members of `A` and the members of `B`. -/
theorem mem_union_iff (x : α) (A B : Set α) :
    (basicNotation α β).2.1 x ((basicNotation α β).2.2.2.2.1 A B) ↔
      (basicNotation α β).2.1 x A ∨ (basicNotation α β).2.1 x B :=
  Iff.rfl

/-- The members of `A ∩ B` are the common members of `A` and `B`. -/
theorem mem_inter_iff (x : α) (A B : Set α) :
    (basicNotation α β).2.1 x ((basicNotation α β).2.2.2.2.2.1 A B) ↔
      (basicNotation α β).2.1 x A ∧ (basicNotation α β).2.1 x B :=
  Iff.rfl

/-- The members of `A \ B` are the members of `A` that are not members of `B`. -/
theorem mem_diff_iff (x : α) (A B : Set α) :
    (basicNotation α β).2.1 x ((basicNotation α β).2.2.2.2.2.2.1 A B) ↔
      (basicNotation α β).2.1 x A ∧ ¬ (basicNotation α β).2.1 x B :=
  Iff.rfl

/-- The members of `{f(x) : x ∈ S}` are the values `f(x)` at the members `x` of `S`. -/
theorem mem_image_iff (f : α → β) (S : Set α) (y : β) :
    y ∈ (basicNotation α β).2.2.2.2.2.2.2.2.1 f S ↔ ∃ x, (basicNotation α β).2.1 x S ∧ f x = y :=
  Iff.rfl

/-- The members of `{x ∈ S : P(x)}` are the members of `S` that satisfy `P`. -/
theorem mem_sep_iff (P : α → Prop) (S : Set α) (x : α) :
    (basicNotation α β).2.1 x ((basicNotation α β).2.2.2.2.2.2.2.2.2 P S) ↔
      (basicNotation α β).2.1 x S ∧ P x :=
  Iff.rfl

/-- `{x ∈ S : P(x)}` is a subset of `S`. -/
theorem sep_subset (P : α → Prop) (S : Set α) :
    (basicNotation α β).2.2.1 ((basicNotation α β).2.2.2.2.2.2.2.2.2 P S) S :=
  fun _ hx => hx.1

/-- The empty set has no elements: `|∅| = 0`. -/
theorem card_empty : (basicNotation α β).2.2.2.2.2.2.2.1 (basicNotation α β).1 = 0 :=
  ncard_empty α

/-- A set with one element has `|{a}| = 1`. -/
theorem card_singleton (a : α) : (basicNotation α β).2.2.2.2.2.2.2.1 {a} = 1 :=
  ncard_singleton a

/-- For finite sets, `|A ∪ B| + |A ∩ B| = |A| + |B|`. -/
theorem card_union_add_card_inter {A B : Set α} (hA : A.Finite) (hB : B.Finite) :
    (basicNotation α β).2.2.2.2.2.2.2.1 ((basicNotation α β).2.2.2.2.1 A B) +
        (basicNotation α β).2.2.2.2.2.2.2.1 ((basicNotation α β).2.2.2.2.2.1 A B) =
      (basicNotation α β).2.2.2.2.2.2.2.1 A + (basicNotation α β).2.2.2.2.2.2.2.1 B :=
  ncard_union_add_ncard_inter A B hA hB

/-- A proper subset of a finite set has fewer elements. -/
theorem card_lt_card_of_ssubset {A B : Set α} (h : (basicNotation α β).2.2.2.1 A B)
    (hB : B.Finite) :
    (basicNotation α β).2.2.2.2.2.2.2.1 A < (basicNotation α β).2.2.2.2.2.2.2.1 B :=
  ncard_lt_ncard ((basicNotation_ssubset A B).mp h) hB

/-- A set with `n` distinct listed elements has `|A| = n`: the number of elements of the set of
the values of an injective family indexed by `Fin n`. -/
theorem card_range_of_injective {n : ℕ} (a : Fin n → α) (ha : Function.Injective a) :
    (basicNotation α β).2.2.2.2.2.2.2.1 (Set.range a) = n := by
  rw [basicNotation_card, Nat.card_range_of_injective ha, Nat.card_fin]

/-- Outside the domain of the source: for the set of all integers, which is infinite, the
eighth component is `0`. -/
theorem card_univ_int : (basicNotation ℤ β).2.2.2.2.2.2.2.1 (Set.univ : Set ℤ) = 0 :=
  Set.infinite_univ.ncard

/-! ### Values on small sets of natural numbers -/

/-- `{0, 1} ⊆ {0, 1}`. -/
theorem subset_pair_pair : (basicNotation ℕ ℕ).2.2.1 {0, 1} {0, 1} :=
  subset_self _

/-- `{0, 1}` is not a proper subset of itself. -/
theorem not_ssubset_pair_pair : ¬ (basicNotation ℕ ℕ).2.2.2.1 {0, 1} {0, 1} :=
  not_ssubset_self _

/-- `{0, 1} ⊊ {0, 1, 2}`. -/
theorem ssubset_pair_triple : (basicNotation ℕ ℕ).2.2.2.1 {0, 1} {0, 1, 2} := by
  refine (ssubset_iff_exists_mem _ _).mpr ⟨?_, 2, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> simp
  · change (2 : ℕ) ∈ ({0, 1, 2} : Set ℕ)
    simp
  · change (2 : ℕ) ∉ ({0, 1} : Set ℕ)
    simp

/-- `{0, 1, 2}` is not a proper subset of `{0, 1}`, although the two sets differ. -/
theorem not_ssubset_triple_pair : ¬ (basicNotation ℕ ℕ).2.2.2.1 {0, 1, 2} {0, 1} := by
  intro h
  have h2 : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := h.1 (by simp)
  simp at h2

/-- `{0, 1} ∪ {1, 2} = {0, 1, 2}`. -/
theorem union_pair_pair : (basicNotation ℕ ℕ).2.2.2.2.1 {0, 1} {1, 2} = {0, 1, 2} := by
  ext x
  change x ∈ ({0, 1} : Set ℕ) ∪ {1, 2} ↔ x ∈ ({0, 1, 2} : Set ℕ)
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `{0, 1} ∩ {1, 2} = {1}`. -/
theorem inter_pair_pair : (basicNotation ℕ ℕ).2.2.2.2.2.1 {0, 1} {1, 2} = {1} := by
  ext x
  change x ∈ ({0, 1} : Set ℕ) ∩ {1, 2} ↔ x ∈ ({1} : Set ℕ)
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `{0, 1, 2} \ {0, 1} = {2}`. -/
theorem diff_triple_pair : (basicNotation ℕ ℕ).2.2.2.2.2.2.1 {0, 1, 2} {0, 1} = {2} := by
  ext x
  change x ∈ ({0, 1, 2} : Set ℕ) \ {0, 1} ↔ x ∈ ({2} : Set ℕ)
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `|{0, 1}| = 2`. -/
theorem card_pair : (basicNotation ℕ ℕ).2.2.2.2.2.2.2.1 {0, 1} = 2 :=
  ncard_pair (by norm_num)

/-- `0` is not a member of the empty set. -/
theorem not_mem_empty_zero : ¬ (basicNotation ℕ ℕ).2.1 0 (basicNotation ℕ ℕ).1 :=
  not_mem_empty 0

/-! ### The examples of the source: `S = {-2, -1, 0, 1, 2}` -/

/-- `{x² : x ∈ S} = {0, 1, 4}` for `S = {-2, -1, 0, 1, 2}`. -/
theorem image_sq :
    (basicNotation ℤ ℤ).2.2.2.2.2.2.2.2.1 (fun x => x ^ 2) {-2, -1, 0, 1, 2} = {0, 1, 4} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp, by norm_num⟩
    · exact ⟨1, by simp, by norm_num⟩
    · exact ⟨2, by simp, by norm_num⟩

/-- `{x ∈ S : x is even} = {-2, 0, 2}` for `S = {-2, -1, 0, 1, 2}`. -/
theorem sep_even :
    (basicNotation ℤ ℤ).2.2.2.2.2.2.2.2.2 (fun x => Even x) {-2, -1, 0, 1, 2} = {-2, 0, 2} := by
  ext x
  constructor
  · rintro ⟨hx, he⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact absurd he (by decide)
    · simp
    · exact absurd he (by decide)
    · simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩

/-- `|S| = 5` for `S = {-2, -1, 0, 1, 2}`. -/
theorem card_S : (basicNotation ℤ ℤ).2.2.2.2.2.2.2.1 {-2, -1, 0, 1, 2} = 5 := by
  have h : ({-2, -1, 0, 1, 2} : Set ℤ) = ((({-2, -1, 0, 1, 2} : Finset ℤ) : Set ℤ)) := by
    push_cast
    rfl
  change Set.ncard ({-2, -1, 0, 1, 2} : Set ℤ) = 5
  rw [h, ncard_coe_finset]
  decide

/-- The squares of the elements of `S = {-2, -1, 0, 1, 2}` form a set of three elements. -/
theorem card_image_sq :
    (basicNotation ℤ ℤ).2.2.2.2.2.2.2.1
      ((basicNotation ℤ ℤ).2.2.2.2.2.2.2.2.1 (fun x => x ^ 2) {-2, -1, 0, 1, 2}) = 3 := by
  rw [image_sq]
  have h : ({0, 1, 4} : Set ℤ) = ((({0, 1, 4} : Finset ℤ) : Set ℤ)) := by
    push_cast
    rfl
  change Set.ncard ({0, 1, 4} : Set ℤ) = 3
  rw [h, ncard_coe_finset]
  decide

/-- The even elements of `S = {-2, -1, 0, 1, 2}` form a proper subset of `S`. -/
theorem ssubset_sep_even :
    (basicNotation ℤ ℤ).2.2.2.1
      ((basicNotation ℤ ℤ).2.2.2.2.2.2.2.2.2 (fun x => Even x) {-2, -1, 0, 1, 2})
      {-2, -1, 0, 1, 2} := by
  refine (ssubset_iff_exists_mem _ _).mpr ⟨sep_subset _ _, 1, ?_, ?_⟩
  · change (1 : ℤ) ∈ ({-2, -1, 0, 1, 2} : Set ℤ)
    simp
  · intro h
    exact absurd h.2 (by decide)

/-- The squares of the elements of `S = {-2, -1, 0, 1, 2}` do not form a subset of `S`, since
`4` is not a member of `S`. -/
theorem not_subset_image_sq :
    ¬ (basicNotation ℤ ℤ).2.2.1
      ((basicNotation ℤ ℤ).2.2.2.2.2.2.2.2.1 (fun x => x ^ 2) {-2, -1, 0, 1, 2})
      {-2, -1, 0, 1, 2} := by
  rw [image_sq]
  intro h
  have h4 : (4 : ℤ) ∈ ({-2, -1, 0, 1, 2} : Set ℤ) := h (by simp)
  simp at h4

/-- `S` without its even elements is `{-1, 1}`, for `S = {-2, -1, 0, 1, 2}`. -/
theorem diff_sep_even :
    (basicNotation ℤ ℤ).2.2.2.2.2.2.1 {-2, -1, 0, 1, 2}
      ((basicNotation ℤ ℤ).2.2.2.2.2.2.2.2.2 (fun x => Even x) {-2, -1, 0, 1, 2}) = {-1, 1} := by
  rw [sep_even]
  ext x
  change x ∈ ({-2, -1, 0, 1, 2} : Set ℤ) \ {-2, 0, 2} ↔ x ∈ ({-1, 1} : Set ℤ)
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ### The relation `A ⊊ B` under its own name -/

/-- The relation `A ⊊ B` is the strict inclusion of Mathlib: `A ⊆ B` and not `B ⊆ A`. -/
theorem isProperSubset_iff_ssubset (A B : Set α) : A.IsProperSubset B ↔ A ⊂ B :=
  ⟨fun h => LE.le.ssubset_of_ne h.1 h.2, fun h => ⟨h.subset, h.ne⟩⟩

/-- `A ⊊ B` exactly when every member of `A` is a member of `B` and some member of `B` is not
a member of `A`. -/
theorem isProperSubset_iff_exists_notMem (A B : Set α) :
    A.IsProperSubset B ↔ (∀ x ∈ A, x ∈ B) ∧ ∃ x ∈ B, x ∉ A := by
  rw [isProperSubset_iff_ssubset, ssubset_iff_exists]
  exact Iff.rfl

/-- No set is a proper subset of itself. -/
theorem not_isProperSubset_self (A : Set α) : ¬ A.IsProperSubset A :=
  fun h => h.2 rfl

/-- A proper subset of a proper subset is a proper subset. -/
theorem isProperSubset_trans {A B D : Set α} (h₁ : A.IsProperSubset B)
    (h₂ : B.IsProperSubset D) : A.IsProperSubset D :=
  (isProperSubset_iff_ssubset A D).mpr
    (((isProperSubset_iff_ssubset A B).mp h₁).trans ((isProperSubset_iff_ssubset B D).mp h₂))

/-- If `A ⊊ B`, then `B` is not a proper subset of `A`, nor even a subset of `A`. -/
theorem not_subset_of_isProperSubset {A B : Set α} (h : A.IsProperSubset B) : ¬ B ⊆ A :=
  fun h' => h.2 (Subset.antisymm h.1 h')

/-- The empty set is a proper subset of exactly the sets that have a member. -/
theorem empty_isProperSubset_iff (A : Set α) : (∅ : Set α).IsProperSubset A ↔ ∃ x, x ∈ A := by
  rw [isProperSubset_iff_ssubset]
  exact Set.empty_ssubset

/-- A proper subset of a finite set has fewer elements. -/
theorem ncard_lt_ncard_of_isProperSubset {A B : Set α} (h : A.IsProperSubset B)
    (hB : B.Finite) : A.ncard < B.ncard :=
  ncard_lt_ncard ((isProperSubset_iff_ssubset A B).mp h) hB

/-- `{0, 1} ⊊ {0, 1, 2}`. -/
theorem isProperSubset_pair_triple : ({0, 1} : Set ℕ).IsProperSubset {0, 1, 2} := by
  refine (isProperSubset_iff_exists_notMem _ _).mpr ⟨?_, 2, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> simp
  · simp
  · simp

/-- `{0, 1}` is not a proper subset of `{0, 1}`, although it is a subset. -/
theorem not_isProperSubset_pair_pair : ¬ ({0, 1} : Set ℕ).IsProperSubset {0, 1} :=
  not_isProperSubset_self _

/-- `{0, 1, 2}` is not a proper subset of `{0, 1}`, although the two sets differ. -/
theorem not_isProperSubset_triple_pair : ¬ ({0, 1, 2} : Set ℕ).IsProperSubset {0, 1} := by
  intro h
  have h2 : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := h.1 (by simp)
  simp at h2

/-- The even elements `{-2, 0, 2}` of `S = {-2, -1, 0, 1, 2}` form a proper subset of `S`. -/
theorem isProperSubset_even_elements :
    ({-2, 0, 2} : Set ℤ).IsProperSubset {-2, -1, 0, 1, 2} := by
  refine (isProperSubset_iff_exists_notMem _ _).mpr ⟨?_, 1, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> simp
  · simp
  · simp

end BasicNotationSanity
