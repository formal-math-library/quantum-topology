import Canon.Published2.AlmostInvariant
import Canon.Published2.RelativeEnds.HFinite.Sanity
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.Interval

/-!
# Tests for almost invariant sets

A subset `Z` of the group `G` itself is `H`-almost invariant exactly if it is `H`-invariant and
differs from `Z g` by an `H`-finite set, for all `g`. A half-line of the integers is almost
invariant over the trivial group of translations, but not over the group of all translations; the
set of even integers is not.
-/

namespace Published2.AlmostInvariant.Sanity

open scoped Pointwise
open MulOpposite RelativeEnds RelativeEnds.HFiniteSanity

variable {G : Type*} [Group G] {H : Subgroup G}

/-- A subset of an `H`-finite set is `H`-finite. -/
theorem isHFinite_mono {S T : Set G} (hT : IsHFinite H T) (h : S ⊆ T) : IsHFinite H S :=
  let ⟨F, hF, hTF⟩ := hT
  ⟨F, hF, h.trans hTF⟩

/-- A subset `Z` of the group `G` itself is `H`-almost invariant exactly if it is invariant under
multiplication by elements of `H` on the left, and differs by an `H`-finite set from each of its
translates `Z g` on the right. -/
theorem isAlmostInvariant_iff (Z : Set G) : IsAlmostInvariant H Z ↔
    (∀ h ∈ H, h • Z = Z) ∧ ∀ g : G, IsHFinite H (symmDiff Z (op g • Z)) := by
  have mem (g a : G) : a ∈ op g • Z ↔ a * g⁻¹ ∈ Z := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← op_inv, op_smul_eq_mul]
  constructor
  · refine fun h => ⟨h.smul_eq, fun g => isHFinite_mono
      (isHFinite_union_iff.2 ⟨h.isHFinite 1 g⁻¹, h.isHFinite g⁻¹ 1⟩) ?_⟩
    rintro a (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨by rwa [smul_eq_mul, mul_one], (mem g a).not.1 h₂⟩
    · exact Or.inr ⟨(mem g a).1 h₁, by rwa [smul_eq_mul, mul_one]⟩
  · refine fun h => ⟨h.1, fun x y => isHFinite_mono
      (IsHFinite.mul_singleton (h.2 (y⁻¹ * x)) x⁻¹) ?_⟩
    rintro g ⟨h₁, h₂⟩
    rw [Set.mul_singleton]
    refine ⟨g * x, Or.inl ⟨h₁, (mem _ _).not.2 ?_⟩, mul_inv_cancel_right g x⟩
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- The complement of an almost invariant set is almost invariant. -/
theorem isAlmostInvariant_compl {X : Type*} [MulAction G X] {Z : Set X}
    (h : IsAlmostInvariant H Z) : IsAlmostInvariant H Zᶜ :=
  ⟨fun k hk => by rw [Set.smul_set_compl, h.smul_eq k hk], fun x y =>
    isHFinite_mono (h.isHFinite y x) fun _ hg => ⟨not_not.1 hg.2, hg.1⟩⟩

/-- A half-line of the integers is almost invariant over the trivial group of translations. -/
theorem isAlmostInvariant_Ici :
    IsAlmostInvariant (⊥ : Subgroup (Multiplicative ℤ)) (Set.Ici (0 : ℤ)) := by
  refine ⟨fun h hh => ?_, fun x y => ?_⟩
  · rw [Subgroup.mem_bot.1 hh, one_smul]
  · rw [isHFinite_bot_iff]
    refine ((Set.finite_Ico (-x) (-y)).image Multiplicative.ofAdd).subset fun g hg => ?_
    exact ⟨g.toAdd, ⟨neg_le_iff_add_nonneg.2 hg.1, lt_neg_iff_add_neg.2 (not_le.1 hg.2)⟩, rfl⟩

/-- The set of the even integers is not almost invariant over the trivial group of translations:
each translation separates `0` and `1` by it, one way or the other. -/
theorem not_isAlmostInvariant_even :
    ¬ IsAlmostInvariant (⊥ : Subgroup (Multiplicative ℤ)) {n : ℤ | Even n} := by
  intro h
  refine Set.infinite_range_of_injective (f := fun n : ℤ => Multiplicative.ofAdd (2 * n))
    (fun m n e => ?_) ((isHFinite_bot_iff.1 (h.isHFinite 0 1)).subset ?_)
  · exact mul_left_cancel₀ two_ne_zero (Multiplicative.ofAdd.injective e)
  · rintro _ ⟨n, rfl⟩
    refine ⟨?_, ?_⟩
    · change Even (2 * n + 0)
      simp
    · exact fun e => Int.even_add_one.1 e (even_two_mul n)

/-- The half-line is not almost invariant over the whole group of translations: it is not invariant
under them. -/
theorem not_isAlmostInvariant_top :
    ¬ IsAlmostInvariant (⊤ : Subgroup (Multiplicative ℤ)) (Set.Ici (0 : ℤ)) := by
  intro h
  have h₀ : (0 : ℤ) ∈ Multiplicative.ofAdd (1 : ℤ) • Set.Ici (0 : ℤ) := by
    rw [h.smul_eq _ trivial, Set.mem_Ici]
  obtain ⟨n, hn, e⟩ := h₀
  have e' : 1 + n = 0 := e
  rw [Set.mem_Ici] at hn
  omega

end Published2.AlmostInvariant.Sanity
