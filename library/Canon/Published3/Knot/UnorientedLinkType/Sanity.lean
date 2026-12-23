import Canon.Published3.Knot.UnorientedLinkType
import Canon.Knot.Basic.Sanity

/-!
# Tests for the types of unoriented links

* Two links with the same number of components have the same type exactly when they are equivalent
  as unoriented links, and links with different numbers of components have different types.
* Relabelling and reversing components does not change the type.
* The trefoil and the unknot have different types, and so have the Hopf link and the trivial link
  with two components.
-/

namespace Published3.UnorientedLinkTypeTest

open Knot Knot.Link
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two links with `n + 1` components have the same type exactly when they are equivalent as
unoriented links with unnumbered components. -/
theorem mk_eq_mk_iff {n : ℕ} (L L' : Link I M (n + 1)) :
    NonemptyUnorientedLinkType.mk L = NonemptyUnorientedLinkType.mk L' ↔
      L.UnorientedEquivalent L' := by
  constructor
  · intro h
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
  · intro h
    exact congrArg (Sigma.mk n) (Quotient.sound h)

/-- Every type is the type of a link. -/
theorem exists_mk_eq (t : NonemptyUnorientedLinkType I M) :
    ∃ (n : ℕ) (L : Link I M (n + 1)), NonemptyUnorientedLinkType.mk L = t := by
  obtain ⟨n, c⟩ := t
  induction c using Quotient.inductionOn with
  | h L => exact ⟨n, L, rfl⟩

/-- Links with different numbers of components have different types. -/
theorem mk_ne_mk {m n : ℕ} (hmn : m ≠ n) (L : Link I M (m + 1)) (L' : Link I M (n + 1)) :
    NonemptyUnorientedLinkType.mk L ≠ NonemptyUnorientedLinkType.mk L' := fun h =>
  hmn (Sigma.mk.inj h).1

/-- Relabelling the components and reversing some of them does not change the type. -/
theorem mk_reorient_reindex {n : ℕ} (L : Link I M (n + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    (ε : Fin (n + 1) → Bool) :
    NonemptyUnorientedLinkType.mk ((L.reindex σ).reorient ε) = NonemptyUnorientedLinkType.mk L :=
  ((mk_eq_mk_iff _ _).2 ⟨σ, ε, IsotopicB.refl _⟩).symm

/-- The trefoil and the unknot have different types. -/
theorem mk_leftTrefoil_ne_mk_unknot :
    NonemptyUnorientedLinkType.mk leftTrefoil ≠ NonemptyUnorientedLinkType.mk unknot := fun h =>
  Sanity.not_unorientedEquivalent_leftTrefoil_unknot ((mk_eq_mk_iff _ _).1 h)

/-- The Hopf link and the trivial link with two components have different types. -/
theorem mk_hopfLink_ne_mk_unlink :
    NonemptyUnorientedLinkType.mk hopfLink ≠ NonemptyUnorientedLinkType.mk (unlink 2) := fun h =>
  Sanity.not_unorientedEquivalent_hopfLink_unlink ((mk_eq_mk_iff _ _).1 h)

/-- The Hopf link with one component reversed has the type of the Hopf link, although the two are
not equivalent as oriented links. -/
theorem mk_reorient_hopfLink :
    NonemptyUnorientedLinkType.mk (hopfLink.reorient ![true, false]) =
        NonemptyUnorientedLinkType.mk hopfLink ∧
      ¬ (hopfLink.reorient ![true, false]).Equivalent hopfLink :=
  ⟨((mk_eq_mk_iff _ _).2 (unorientedEquivalent_reorient hopfLink _)).symm,
    Knot.not_equivalent_reorient_hopfLink⟩

end Published3.UnorientedLinkTypeTest
