/-
Tests for small symmetric subsets of an abelian group.
-/
import Canon.RelativeModular.SmallSet
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Tests for `RelativeModular.IsSmallSymmetric`

The source's example (the image of `ℤ` in `ℂ/2ℤ`), non-examples (the whole group, a subgroup of
finite index, a set that is not symmetric, any nonempty subset of a finite group) and the first
properties (a pointwise reformulation, monotonicity, the case of a subgroup).
-/

namespace RelativeModular

open scoped Pointwise

section Properties

variable {G : Type*} [AddCommGroup G]

/-- Pointwise form: `X` is closed under negation and every finite family of translates of `X`
misses some element of the group. -/
theorem isSmallSymmetric_iff_forall_exists {X : Set G} :
    IsSmallSymmetric X ↔
      (∀ x, x ∈ X ↔ -x ∈ X) ∧ ∀ s : Finset G, ∃ y, ∀ g ∈ s, y - g ∉ X := by
  unfold IsSmallSymmetric
  refine and_congr ?_ (forall_congr' fun s => ?_)
  · constructor
    · intro h x
      constructor
      · intro hx
        rw [← h]
        simpa using hx
      · intro hx
        have : x ∈ -X := by simpa using hx
        rwa [h] at this
    · intro h
      ext x
      simp only [Set.mem_neg]
      exact (h x).symm
  · rw [Ne, Set.eq_univ_iff_forall, not_forall]
    refine exists_congr fun y => ?_
    simp only [Set.mem_iUnion, not_exists, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]

/-- The empty set is small and symmetric. -/
theorem isSmallSymmetric_empty : IsSmallSymmetric (∅ : Set G) := by
  rw [isSmallSymmetric_iff_forall_exists]
  exact ⟨fun x => by simp, fun _ => ⟨0, fun _ _ => by simp⟩⟩

/-- Non-example: the whole group is not small. -/
theorem not_isSmallSymmetric_univ : ¬ IsSmallSymmetric (Set.univ : Set G) := by
  rw [isSmallSymmetric_iff_forall_exists]
  rintro ⟨-, h⟩
  obtain ⟨y, hy⟩ := h {0}
  exact hy 0 (by simp) (Set.mem_univ _)

/-- A small symmetric set has nonempty complement: generic degrees exist. -/
theorem exists_notMem_of_isSmallSymmetric {X : Set G} (h : IsSmallSymmetric X) :
    ∃ g, g ∉ X := by
  rw [isSmallSymmetric_iff_forall_exists] at h
  obtain ⟨y, hy⟩ := h.2 {0}
  exact ⟨y, by simpa using hy 0 (by simp)⟩

/-- The complement of a small symmetric set is symmetric too. -/
theorem neg_notMem_of_isSmallSymmetric {X : Set G} (h : IsSmallSymmetric X) {g : G}
    (hg : g ∉ X) : -g ∉ X := by
  rw [isSmallSymmetric_iff_forall_exists] at h
  intro hg'
  exact hg (by simpa using (h.1 (-g)).1 hg')

/-- A symmetric subset of a small symmetric set is small and symmetric. -/
theorem isSmallSymmetric_of_subset {X Y : Set G} (hY : IsSmallSymmetric Y) (hXY : X ⊆ Y)
    (hX : -X = X) : IsSmallSymmetric X := by
  refine ⟨hX, fun s hs => hY.2 s ?_⟩
  rw [Set.eq_univ_iff_forall] at hs ⊢
  intro y
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 (hs y)
  obtain ⟨hgs, hg⟩ := Set.mem_iUnion.1 hg
  exact Set.mem_iUnion.2 ⟨g, Set.mem_iUnion.2 ⟨hgs, Set.vadd_set_mono hXY hg⟩⟩

/-- A symmetric set contained in the kernel of a homomorphism onto an infinite group is
small: each translate lies in one fibre. -/
theorem isSmallSymmetric_of_subset_ker {A : Type*} [AddCommGroup A] [Infinite A] (φ : G →+ A)
    (hφ : Function.Surjective φ) {X : Set G} (hX : -X = X) (hker : ∀ x ∈ X, φ x = 0) :
    IsSmallSymmetric X := by
  rw [isSmallSymmetric_iff_forall_exists]
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun s => ?_⟩
  · rw [← hX]
    simpa using hx
  · have h : x ∈ -X := by simpa using hx
    rwa [hX] at h
  · classical
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (s.image φ)
    obtain ⟨y, rfl⟩ := hφ a
    refine ⟨y, fun g hgs hg => ha ?_⟩
    rw [Finset.mem_image]
    exact ⟨g, hgs, by have := hker _ hg; rw [map_sub, sub_eq_zero] at this; exact this.symm⟩

/-- Non-example: in a finite group no nonempty subset is small. -/
theorem not_isSmallSymmetric_of_finite [Finite G] {X : Set G} (hX : X.Nonempty) :
    ¬ IsSmallSymmetric X := by
  classical
  rw [isSmallSymmetric_iff_forall_exists]
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := hX
  have := Fintype.ofFinite G
  obtain ⟨y, hy⟩ := h Finset.univ
  exact hy (y - x) (Finset.mem_univ _) (by simpa using hx)

/-- A subgroup is small and symmetric exactly when it has infinite index. -/
theorem isSmallSymmetric_addSubgroup_iff (H : AddSubgroup G) :
    IsSmallSymmetric (H : Set G) ↔ H.index = 0 := by
  classical
  rw [isSmallSymmetric_iff_forall_exists]
  constructor
  · rintro ⟨-, h⟩
    by_contra hH
    have hfin : H.FiniteIndex := ⟨hH⟩
    have : Finite (G ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
    have := Fintype.ofFinite (G ⧸ H)
    obtain ⟨y, hy⟩ := h (Finset.univ.image (Quotient.out : G ⧸ H → G))
    refine hy (Quotient.out (QuotientAddGroup.mk y : G ⧸ H))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
    have : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk y : G ⧸ H)) : G ⧸ H) =
        QuotientAddGroup.mk y := Quotient.out_eq _
    rw [QuotientAddGroup.eq] at this
    have h2 : y - Quotient.out (QuotientAddGroup.mk y : G ⧸ H) =
        -Quotient.out (QuotientAddGroup.mk y : G ⧸ H) + y := by abel
    rw [SetLike.mem_coe, h2]
    exact this
  · intro hH
    refine ⟨fun x => by simp, fun s => ?_⟩
    have : Infinite (G ⧸ H) := by
      rw [AddSubgroup.index, Nat.card_eq_zero] at hH
      rcases hH with hH | hH
      · exact (hH.false (QuotientAddGroup.mk 0)).elim
      · exact hH
    obtain ⟨a, ha⟩ :=
      Infinite.exists_notMem_finset (s.image (QuotientAddGroup.mk : G → G ⧸ H))
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨y, fun g hgs hg => ha ?_⟩
    rw [Finset.mem_image]
    refine ⟨g, hgs, ?_⟩
    rw [QuotientAddGroup.eq]
    have h2 : -g + y = y - g := by abel
    rw [h2]
    exact hg

/-- A finite symmetric subset of an infinite group is small. -/
theorem isSmallSymmetric_of_finite [Infinite G] {X : Set G} (hX : -X = X) (h : X.Finite) :
    IsSmallSymmetric X :=
  ⟨hX, fun s hs => Set.infinite_univ (hs ▸ s.finite_toSet.biUnion fun _ _ => h.image _)⟩

/-- The union of finitely many subgroups of infinite index is small and symmetric. -/
theorem isSmallSymmetric_biUnion_addSubgroup {ι : Type*} (t : Finset ι) (H : ι → AddSubgroup G)
    (h : ∀ i ∈ t, (H i).index = 0) : IsSmallSymmetric (⋃ i ∈ t, (H i : Set G)) := by
  refine ⟨by ext x; simp, fun s hs => ?_⟩
  obtain ⟨k, hk, hk'⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover (s := s ×ˢ t)
    (H := fun i => H i.2) (g := fun i => i.1) (by
      rw [Set.eq_univ_iff_forall] at hs ⊢
      intro x
      have hx := hs x
      simp only [Set.mem_iUnion, Set.mem_vadd_set, Finset.mem_product, exists_prop,
        Prod.exists] at hx ⊢
      obtain ⟨g, hg, y, ⟨i, hi, hy⟩, e⟩ := hx
      exact ⟨g, i, ⟨hg, hi⟩, y, hy, e⟩)
  exact hk'.index_ne_zero (h _ (Finset.mem_product.1 hk).2)

end Properties

section Examples

/-- Non-example: the even integers have index two in `ℤ`, so they are not small. -/
theorem not_isSmallSymmetric_even : ¬ IsSmallSymmetric {n : ℤ | Even n} := by
  classical
  rw [isSmallSymmetric_iff_forall_exists]
  rintro ⟨-, h⟩
  obtain ⟨y, hy⟩ := h {0, 1}
  have h0 := hy 0 (by simp)
  have h1 := hy 1 (by simp)
  simp only [Set.mem_ofPred_eq, sub_zero] at h0 h1
  rcases Int.even_or_odd y with he | ho
  · exact h0 he
  · exact h1 (by simpa [Int.even_sub_one] using ho)

/-- Non-example: the singleton `{1}` of `ℤ` misses every finite family of its translates, yet
it is not symmetric. -/
theorem not_isSmallSymmetric_singleton_one : ¬ IsSmallSymmetric ({1} : Set ℤ) := by
  rw [isSmallSymmetric_iff_forall_exists]
  rintro ⟨h, -⟩
  have := (h 1).1 rfl
  simp at this

/-- The symmetric pair `{1, -1}` of `ℤ` is small and symmetric: the group is infinite. -/
theorem isSmallSymmetric_pair : IsSmallSymmetric ({1, -1} : Set ℤ) := by
  classical
  rw [isSmallSymmetric_iff_forall_exists]
  refine ⟨fun x => ?_, fun s => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_inj]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h)
      · right; omega
      · left; exact h
  · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (s.image (· + 1) ∪ s.image (· - 1))
    refine ⟨y, fun g hg => ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hy.1 g hg (by omega), fun h => hy.2 g hg (by omega)⟩

/-- The imaginary part, as a homomorphism on `ℂ/2ℤ`. -/
noncomputable def imQuot : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) →+ ℝ :=
  QuotientAddGroup.lift _ Complex.imAddGroupHom (by
    intro x hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    simp)

/-- The example of the source: the image `ℤ/2ℤ` of the integers in `ℂ/2ℤ` is small and
symmetric. -/
theorem isSmallSymmetric_range_intCast :
    IsSmallSymmetric
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  refine isSmallSymmetric_of_subset_ker imQuot ?_ ?_ ?_
  · intro t
    refine ⟨((t * Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), ?_⟩
    simp [imQuot]
  · ext x
    simp only [Set.mem_neg, Set.mem_range]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, by rw [Int.cast_neg, QuotientAddGroup.mk_neg, hn, neg_neg]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by rw [Int.cast_neg, QuotientAddGroup.mk_neg]⟩
  · rintro _ ⟨n, rfl⟩
    simp [imQuot]

/-- Non-example: the image of the even integers in `ℂ/2ℤ` is `{0}`; the image of `ℤ` has two
elements, so it is not all of `ℂ/2ℤ`, and the class of `1/2` is a generic degree. -/
theorem half_notMem_range_intCast :
    (((1 / 2 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨m, hm⟩ := hn
  have h := congrArg Complex.re hm
  simp at h
  have h2 : (2 * (m : ℝ) + n : ℝ) = 1 / 2 := by linarith
  have h3 : ((2 * (2 * m + n) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h4 : (2 * (2 * m + n) : ℤ) = 1 := by exact_mod_cast h3
  omega

end Examples

end RelativeModular
