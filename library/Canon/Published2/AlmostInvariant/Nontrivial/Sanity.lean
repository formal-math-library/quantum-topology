import Canon.Published2.AlmostInvariant.Nontrivial
import Canon.Published2.AlmostInvariant.Sanity

/-!
# Tests for nontrivial almost invariant sets

An almost invariant subset of the group itself is nontrivial exactly if neither it nor its
complement is `H`-finite. A half-line of the integers is nontrivial; the subgroup `H` is an almost
invariant set that is neither empty nor, for a proper subgroup, everything, but it is trivial. If
there is a nontrivial set, the subgroup has infinite index.
-/

namespace Published2.AlmostInvariant.NontrivialSanity

open scoped Pointwise
open RelativeEnds RelativeEnds.HFiniteSanity Sanity

variable {G : Type*} [Group G] {H : Subgroup G} {X : Type*} [MulAction G X] {Z : Set X}

/-- The choice of the point does not matter. -/
theorem not_isHFinite (h : IsNontrivial H Z) (x : X) :
    ¬ IsHFinite H {g : G | g • x ∈ Z} ∧ ¬ IsHFinite H {g : G | g • x ∉ Z} := by
  obtain ⟨y, h₁, h₂⟩ := h.exists_not_isHFinite
  refine ⟨fun hx => h₁ (isHFinite_mono (isHFinite_union_iff.2 ⟨hx, h.isHFinite y x⟩)
    fun g hg => ?_), fun hx => h₂ (isHFinite_mono (isHFinite_union_iff.2
      ⟨hx, h.isHFinite x y⟩) fun g hg => ?_)⟩
  · by_cases h' : g • x ∈ Z
    · exact Or.inl h'
    · exact Or.inr ⟨hg, h'⟩
  · by_cases h' : g • x ∈ Z
    · exact Or.inr ⟨h', hg⟩
    · exact Or.inl h'

/-- On the group itself: neither the set nor its complement is `H`-finite. -/
theorem isNontrivial_iff (Z : Set G) :
    IsNontrivial H Z ↔ IsAlmostInvariant H Z ∧ ¬ IsHFinite H Z ∧ ¬ IsHFinite H Zᶜ := by
  have e₁ : {g : G | g • (1 : G) ∈ Z} = Z := by simp
  have e₂ : {g : G | g • (1 : G) ∉ Z} = Zᶜ := by ext; simp
  refine ⟨fun h => ⟨h.toIsAlmostInvariant, ?_⟩, fun h => ⟨h.1, 1, by rw [e₁, e₂]; exact h.2⟩⟩
  have := not_isHFinite h 1
  rwa [e₁, e₂] at this

/-- The complement of a nontrivial almost invariant set is one. -/
theorem isNontrivial_compl (h : IsNontrivial H Z) : IsNontrivial H Zᶜ := by
  obtain ⟨x, h₁, h₂⟩ := h.exists_not_isHFinite
  exact ⟨isAlmostInvariant_compl h.toIsAlmostInvariant, x, h₂, by simpa using h₁⟩

/-- A nontrivial almost invariant set is neither empty nor everything. -/
theorem isNontrivial_ne (h : IsNontrivial H Z) : Z ≠ ∅ ∧ Z ≠ Set.univ := by
  obtain ⟨x, h₁, h₂⟩ := h.exists_not_isHFinite
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact h₁ ⟨∅, Set.finite_empty, by simp⟩
  · rintro rfl
    exact h₂ ⟨∅, Set.finite_empty, by simp⟩

/-- If there is a nontrivial `H`-almost invariant set, then `H` has infinite index. -/
theorem not_finiteIndex (h : IsNontrivial H Z) : ¬ H.FiniteIndex := by
  obtain ⟨x, h₁, -⟩ := h.exists_not_isHFinite
  exact fun hH => h₁ (isHFinite_mono (isHFinite_univ_iff.2 hH) (Set.subset_univ _))

/-- A half-line of the integers is a nontrivial almost invariant set over the trivial group. -/
theorem isNontrivial_Ici :
    IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) (Set.Ici (0 : ℤ)) := by
  refine ⟨isAlmostInvariant_Ici, 0, fun h => ?_, fun h => ?_⟩
  · refine Set.infinite_range_of_injective (f := fun n : ℕ => Multiplicative.ofAdd (n : ℤ))
      (fun m n e => Int.ofNat.inj e) ((isHFinite_bot_iff.1 h).subset ?_)
    rintro _ ⟨n, rfl⟩
    exact (by omega : (0 : ℤ) ≤ n + 0)
  · refine Set.infinite_range_of_injective (f := fun n : ℕ => Multiplicative.ofAdd (-1 - n : ℤ))
      (fun m n e => ?_) ((isHFinite_bot_iff.1 h).subset ?_)
    · have e' : (-1 - m : ℤ) = -1 - n := Multiplicative.ofAdd.injective e
      omega
    · rintro _ ⟨n, rfl⟩
      exact (by omega : ¬ (0 : ℤ) ≤ -1 - n + 0)

/-- The subgroup `H` is an `H`-almost invariant subset of the group that is not nontrivial. -/
theorem not_isNontrivial_coe :
    IsAlmostInvariant H (H : Set G) ∧ ¬ IsNontrivial H (H : Set G) := by
  have hH : IsHFinite H (H : Set G) := ⟨{1}, Set.finite_singleton 1, by simp⟩
  refine ⟨(isAlmostInvariant_iff _).2 ⟨fun h hh => smul_coe_set hh, fun g => ?_⟩,
    fun h => ((isNontrivial_iff _).1 h).2.1 hH⟩
  refine isHFinite_mono (isHFinite_union_iff.2 ⟨hH, IsHFinite.mul_singleton hH g⟩) ?_
  rw [Set.mul_singleton]
  exact Set.union_subset_union Set.sdiff_subset Set.sdiff_subset

/-- Over the trivial group of translations of the integers, neither the set with the one element `0`
nor its complement is a nontrivial almost invariant set, though both are almost invariant. -/
theorem not_isNontrivial_singleton :
    ¬ IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) ({0} : Set ℤ) ∧
      ¬ IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) ({0}ᶜ : Set ℤ) := by
  have key : ¬ IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) ({0} : Set ℤ) := fun h => by
    refine (not_isHFinite h 0).1 (isHFinite_bot_iff.2 ((Set.finite_singleton 1).subset ?_))
    intro g hg
    have e : g.toAdd + 0 = 0 := hg
    exact Multiplicative.toAdd.injective (by simpa using e)
  exact ⟨key, fun h => key (by simpa using isNontrivial_compl h)⟩

end Published2.AlmostInvariant.NontrivialSanity
