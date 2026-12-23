/-
Tests of link invariants.
-/
import Canon.Published2.LinkInvariant
import Canon.Knot.Invariant
import Canon.Lemmas.Knot.HopfWithCircleLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Tests of link invariants

The functions on the set of classes of links without numbers are the link invariants that do not
depend on the numbering (`exists_invariant_iff`); for knots they are all the invariants
(`isLinkInvariant_knot_iff`).  The linking number of two components is a link invariant
(`isLinkInvariant_linkingNumber`), and it depends on the numbering
(`exists_linkingNumber_reindex_ne`).  The position of a point of a knot is no invariant
(`not_isLinkInvariant_point`).
-/

namespace Published2.LinkInvariant.Sanity

open scoped Manifold
open Knot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {S : Type*}

/-- The functions on the set of classes of links without numbers are the link invariants that do not
depend on the numbering of the components. -/
theorem exists_invariant_iff (f : Link I M n → S) :
    (∃ F : Link.Invariant I M n S, ∀ L, F (Link.Class.mk L) = f L) ↔
      IsLinkInvariant f ∧ ∀ (L : Link I M n) (σ : Equiv.Perm (Fin n)), f (L.reindex σ) = f L := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun L L' h => ?_, fun L σ => ?_⟩
    · rw [← hF, ← hF]
      exact congrArg F (Quot.sound h.equivalent)
    · rw [← hF, ← hF]
      exact congrArg F (Quot.sound (Link.equivalent_reindex L σ)).symm
  · rintro ⟨h, hσ⟩
    exact ⟨Quot.lift f fun L L' ⟨σ, hL⟩ => (hσ L σ).symm.trans (h _ _ hL), fun _ => rfl⟩

/-- A function on knots is a knot invariant exactly if it comes from a function on the set of
isotopy classes of knots. -/
theorem isLinkInvariant_knot_iff (f : Link I M 1 → S) :
    IsLinkInvariant f ↔ ∃ F : Link.Invariant I M 1 S, ∀ K, F (Link.Class.mk K) = f K := by
  rw [exists_invariant_iff, and_iff_left]
  intro L σ
  rw [Subsingleton.elim σ 1]
  rfl

end General

/-- The linking number of two components is a link invariant. -/
theorem isLinkInvariant_linkingNumber {n : ℕ} (i j : Fin n) :
    IsLinkInvariant fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n => L.linkingNumber i j :=
  fun _ _ h => h.linkingNumber_eq i j

/-- The linking number of the first two components depends on the numbering of the components. -/
theorem exists_linkingNumber_reindex_ne :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3) (σ : Equiv.Perm (Fin 3)),
      (L.reindex σ).linkingNumber 0 1 ≠ L.linkingNumber 0 1 := by
  refine ⟨hopfWithCircle, Equiv.swap 1 2, ?_⟩
  rw [Link.linkingNumber_reindex, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
    Equiv.swap_apply_left, linkingNumber_hopfWithCircle_zero_one,
    linkingNumber_hopfWithCircle_zero_two]
  decide

/-- The position of a point of a knot is not a knot invariant. -/
theorem not_isLinkInvariant_point :
    ¬ IsLinkInvariant fun K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => K 0 1 := by
  intro h
  have h1 : leftTrefoil 0 1 = leftTrefoil 0 (-1) := h _ _ leftTrefoil_isotopic_reverse
  obtain ⟨-, k, hk⟩ := leftTrefoil.injective h1
  have hk0 : (0 : ℝ) < k := by
    by_contra! h0
    linarith [mul_nonneg (neg_nonneg.2 h0) Real.two_pi_pos.le]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hk0 : 0 < k)
  nlinarith [Real.pi_gt_three, Real.two_pi_pos]

end Published2.LinkInvariant.Sanity
