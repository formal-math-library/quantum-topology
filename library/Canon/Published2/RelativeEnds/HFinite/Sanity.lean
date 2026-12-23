/-
Tests for subsets that are finite modulo a subgroup.
-/
import Canon.Published2.RelativeEnds.HFinite
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.GroupTheory.Index

/-!
# Tests for subsets that are finite modulo a subgroup

The `H`-finite subsets are those with a finite image in the quotient by the right cosets.  In the
group of permutations of the natural numbers, with `H` the stabiliser of `0`, they are the sets of
permutations that bring only finitely many numbers to `0`.
-/

namespace Published2.RelativeEnds.HFiniteSanity

open scoped Pointwise

variable {G : Type*} [Group G] {H : Subgroup G} {A B : Set G}

/-- **A subset is `H`-finite exactly when its image in the set `H \ G` of right cosets is
finite.** -/
theorem isHFinite_iff_finite_image :
    IsHFinite H A ↔ (Quotient.mk (QuotientGroup.rightRel H) '' A).Finite := by
  constructor
  · rintro ⟨F, hF, hA⟩
    refine (hF.image (Quotient.mk (QuotientGroup.rightRel H))).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h, hh, f, hf, rfl⟩ := Set.mem_mul.1 (hA ha)
    exact ⟨f, hf, Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using hh))⟩
  · intro h
    obtain ⟨F, -, hF⟩ := Set.exists_subset_bijOn A (Quotient.mk (QuotientGroup.rightRel H))
    refine ⟨F, hF.finite_iff_finite.2 h, fun a ha => ?_⟩
    obtain ⟨f, hf, e⟩ := hF.surjOn (Set.mem_image_of_mem _ ha)
    exact Set.mem_mul.2 ⟨a * f⁻¹, QuotientGroup.rightRel_apply.1 (Quotient.exact e), f, hf, by simp⟩

/-- For the trivial subgroup these are the finite subsets. -/
theorem isHFinite_bot_iff : IsHFinite ⊥ A ↔ A.Finite := by
  refine ⟨fun ⟨F, hF, hA⟩ => hF.subset (by simpa using hA), fun h => ⟨A, h, by simp⟩⟩

/-- **The whole group is `H`-finite exactly when `H` has finite index.** -/
theorem isHFinite_univ_iff : IsHFinite H Set.univ ↔ H.FiniteIndex := by
  rw [isHFinite_iff_finite_image, Set.image_univ, Set.range_eq_univ.2 Quotient.mk_surjective,
    Set.finite_univ_iff, Subgroup.finiteIndex_iff_finite_quotient]
  exact (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).finite_iff

/-- Subsets and unions of `H`-finite sets are `H`-finite. -/
theorem isHFinite_union_iff : IsHFinite H (A ∪ B) ↔ IsHFinite H A ∧ IsHFinite H B := by
  simp only [isHFinite_iff_finite_image, Set.image_union, Set.finite_union]

/-- Translates on the right of `H`-finite sets are `H`-finite. -/
theorem IsHFinite.mul_singleton (h : IsHFinite H A) (g : G) : IsHFinite H (A * {g}) := by
  obtain ⟨F, hF, hA⟩ := h
  exact ⟨F * {g}, hF.mul (Set.finite_singleton g), by
    rw [← mul_assoc]
    exact Set.mul_subset_mul_right hA⟩

/-- **Permutations of the natural numbers.**  For the stabiliser `H` of the number `0`, a set of
permutations is `H`-finite exactly when only finitely many numbers are brought to `0` by its
members: the right coset `H g` consists of the permutations that bring the same number to `0` as
`g`. -/
theorem isHFinite_stabilizer_iff {A : Set (Equiv.Perm ℕ)} :
    IsHFinite (MulAction.stabilizer (Equiv.Perm ℕ) 0) A ↔ ((fun σ => σ⁻¹ 0) '' A).Finite := by
  constructor
  · rintro ⟨F, hF, hA⟩
    refine (hF.image fun σ => σ⁻¹ 0).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h, hh, f, hf, rfl⟩ := Set.mem_mul.1 (hA ha)
    refine ⟨f, hf, ?_⟩
    have h0 : h⁻¹ 0 = 0 := (inv_mem hh : h⁻¹ ∈ MulAction.stabilizer (Equiv.Perm ℕ) 0)
    show f⁻¹ 0 = (h * f)⁻¹ 0
    rw [mul_inv_rev, Equiv.Perm.mul_apply, h0]
  · intro h
    obtain ⟨F, -, hF⟩ := Set.exists_subset_bijOn A fun σ => σ⁻¹ 0
    refine ⟨F, hF.finite_iff_finite.2 h, fun a ha => ?_⟩
    obtain ⟨f, hf, e⟩ := hF.surjOn (Set.mem_image_of_mem _ ha)
    refine Set.mem_mul.2 ⟨a * f⁻¹, ?_, f, hf, by simp⟩
    show a (f⁻¹ 0) = 0
    rw [show f⁻¹ 0 = a⁻¹ 0 from e]
    exact a.apply_symm_apply 0

end Published2.RelativeEnds.HFiniteSanity
