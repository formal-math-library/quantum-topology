/-
Tests of the sets of 1-morphisms closed under adjoints.
-/
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.UnboundedEnd
import Canon.Published2.HigherCat.AdjointClosed
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# Tests of the sets closed under adjoints

All 1-morphisms together are closed under adjoints exactly when there are adjoints for 1-morphisms,
unions of closed sets are closed, so that there is a largest one, and the condition is computed in
2-categories with one object given by ordered monoids.
-/

namespace Published2.HigherCat.AdjointClosedSanity

universe u

open CategoryTheory Simplicial Opposite Set _root_.HigherCat

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- **Property.** All `j`-morphisms together are closed under adjoints exactly when the n-uple
simplicial space admits adjoints for `j`-morphisms. -/
theorem isAdjointClosed_univ_iff {N : ℕ} (j : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    IsAdjointClosed (X.cells j) univ ↔ AdmitsAdjoints j X := by
  simp [IsAdjointClosed, AdmitsAdjoints]

/-- **Property.** A union of sets closed under adjoints is closed under adjoints; so there is a
largest such set. -/
theorem isAdjointClosed_sUnion {S : Set (Set (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌))}
    (h : ∀ A ∈ S, IsAdjointClosed Y A) : IsAdjointClosed Y (⋃₀ S) := by
  rintro f ⟨A, hA, hf⟩
  obtain ⟨⟨l, hl, hlf⟩, r, hr, hfr⟩ := h A hA f hf
  exact ⟨⟨l, ⟨A, hA, hl⟩, hlf⟩, r, ⟨A, hA, hr⟩, hfr⟩

section Monoid

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- **Value.** In the 2-category with one object, the elements of an ordered monoid as 1-morphisms
and the inequalities as 2-morphisms, the set of the elements `x` in `A` is closed under adjoints
when for every `x` in `A` there are `l` and `r` in `A` with `1 ≤ l * x`, `x * l ≤ 1`, `1 ≤ x * r`
and `r * x ≤ 1`. -/
theorem isAdjointClosed_monoidNerve_iff (A : Set M) :
    IsAdjointClosed (monoidNerve M) (monoidNerve.arrow '' A) ↔
      ∀ x ∈ A, (∃ l ∈ A, 1 ≤ l * x ∧ x * l ≤ 1) ∧ ∃ r ∈ A, 1 ≤ x * r ∧ r * x ≤ 1 := by
  have h (x y : M) : AdmitsAdjoints.IsAdjointPair (monoidNerve M) (monoidNerve.arrow x)
      (monoidNerve.arrow y) ↔ 1 ≤ x * y ∧ y * x ≤ 1 := by
    refine (monoidNerve.exists_simplex_edges_iff (fun ω =>
      (unitCounitCell_iff_adjunctionArrows ω).trans (monoidNerve.cell_iff ω)) _ _).trans ?_
    rw [monoidNerve.chain_arrow, monoidNerve.chain_arrow]
  simp only [IsAdjointClosed, forall_mem_image, exists_mem_image, h]

end Monoid

/-- **Example.** For the ordered group of integers the even integers are closed under adjoints: the
adjoints of `a` are `-a`. -/
theorem isAdjointClosed_even : IsAdjointClosed (monoidNerve (Multiplicative ℤ))
    (monoidNerve.arrow '' {x | Even (Multiplicative.toAdd x)}) := by
  refine (isAdjointClosed_monoidNerve_iff _).2 fun x hx => ?_
  have hx' : x⁻¹ ∈ {x : Multiplicative ℤ | Even (Multiplicative.toAdd x)} := Even.neg hx
  exact ⟨⟨x⁻¹, hx', (inv_mul_cancel x).ge, (mul_inv_cancel x).le⟩,
    x⁻¹, hx', (mul_inv_cancel x).ge, (inv_mul_cancel x).le⟩

/-- **Non-example.** For the ordered group of integers the set with the single element `1` is not
closed under adjoints: the adjoint `-1` is missing. -/
theorem not_isAdjointClosed_singleton : ¬ IsAdjointClosed (monoidNerve (Multiplicative ℤ))
    (monoidNerve.arrow '' {Multiplicative.ofAdd 1}) := by
  intro h
  obtain ⟨-, r, hr, -, h2⟩ := (isAdjointClosed_monoidNerve_iff _).1 h _ rfl
  obtain rfl : r = Multiplicative.ofAdd 1 := hr
  exact absurd h2 (by decide)

/-- **Non-example.** Among the unbounded monotone self-maps of the natural numbers every map has a
left adjoint, and the successor map has no right adjoint, so they are not closed under adjoints. -/
theorem not_isAdjointClosed_unboundedEnd : ¬ IsAdjointClosed (monoidNerve UnboundedEnd)
    (monoidNerve.arrow '' univ) := by
  intro h
  obtain ⟨-, r, -, hr⟩ := (isAdjointClosed_monoidNerve_iff _).1 h UnboundedEnd.succ trivial
  exact UnboundedEnd.not_exists_right_adjoint_succ ⟨r, hr⟩

end Published2.HigherCat.AdjointClosedSanity
