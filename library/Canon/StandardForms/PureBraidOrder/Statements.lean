import Canon.Braid.KimRolfsenOrder
import Canon.Braid.Positive
import Canon.Braid.Pure

/-!
# Kim and Rolfsen's theorem on positive pure braids

The ordering of the pure braid groups by Artin combing and the Magnus ordering of free groups is
a bi-ordering for which the non-trivial positive pure braids exceed the identity and every
non-empty set of positive pure braids has a least element.
-/

namespace StandardForms.PureBraidOrder

open Braid Braid.PureBraidGroup

/-- **Kim and Rolfsen's theorem on positive pure braids.**  Let `n ≥ 2`; strands and generators
are numbered from 0, and for a strand `j` let `U j` be the subgroup of the pure braid group that
the braids `A i j`, `i < j`, generate (it is trivial for `j = 0`).  Then

* each `U j` is free on these braids, by an isomorphism `e j` from the free group on the strands
  `i < j`, and the pure braid with given Artin coordinates is the product of their images under
  the `e j`, earlier strands further left;
* every pure braid is in exactly one way a product of one element of each `U j`, in that order,
  so that it has exactly one family of coordinates;
* the Magnus expansion of every free group of finite rank into integer power series in
  non-commuting variables, from which the ordering is built, is injective;
* the ordering of Kim and Rolfsen is a strict total order of the pure braid group and is
  invariant under multiplication on the left and on the right;
* every pure braid other than `1` that is a product of the `σ i` without inverses is greater
  than `1`;
* every non-empty set of such products in the pure braid group, the empty product allowed, has
  a least element.

Catalogue: qt-thm-w-std-positive-pure-braids-are-well-ordered-by-the-kim -/
theorem kimRolfsen_positive_wellOrdered (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : (j : Fin n) → FreeGroup (Fin j) ≃* ↥(Subgroup.closure
          {x : ↥(PureBraidGroup n) | ∃ i : Fin n, i < j ∧ (x : BraidGroup n) = A i j}),
        (∀ (j : Fin n) (i : Fin j), ((e j (FreeGroup.of i) : ↥(PureBraidGroup n)) : BraidGroup n) =
          A (Fin.castLE j.isLt.le i) j) ∧
        ∀ b : (j : Fin n) → FreeGroup (Fin j), combedProduct n b =
          ((List.finRange n).map fun j => (e j (b j) : ↥(PureBraidGroup n))).prod) ∧
      (∀ β : ↥(PureBraidGroup n), ∃! c : Fin n → ↥(PureBraidGroup n),
        (∀ j, c j ∈ Subgroup.closure
          {x : ↥(PureBraidGroup n) | ∃ i : Fin n, i < j ∧ (x : BraidGroup n) = A i j}) ∧
        ((List.finRange n).map c).prod = β) ∧
      Function.Bijective (combedProduct n) ∧
      (∀ k : ℕ, Function.Injective (FreeGroup.magnus ℤ (Fin k))) ∧
      IsStrictTotalOrder ↥(PureBraidGroup n) KimRolfsenLT ∧
      (∀ β β' γ δ : ↥(PureBraidGroup n),
        KimRolfsenLT β β' → KimRolfsenLT (γ * β * δ) (γ * β' * δ)) ∧
      (∀ β : ↥(PureBraidGroup n),
        (β : BraidGroup n) ∈ positiveSubmonoid n → β ≠ 1 → KimRolfsenLT 1 β) ∧
      ∀ S : Set ↥(PureBraidGroup n), S.Nonempty →
        (∀ β ∈ S, (β : BraidGroup n) ∈ positiveSubmonoid n) →
          ∃ b ∈ S, ∀ c ∈ S, c ≠ b → KimRolfsenLT b c := sorry

end StandardForms.PureBraidOrder
