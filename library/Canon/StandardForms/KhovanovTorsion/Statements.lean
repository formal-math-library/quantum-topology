/-
Shumakovitch's theorem on 2-torsion for all alternating links: statement.
-/
import Canon.Khovanov.LinkCohomology
import Canon.Knot.Alternating
import Canon.Knot.HopfChain
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Canon.StandardForms.SplitAlong
import Canon.StandardForms.SplitComponent
import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion of order two in the Khovanov homology of alternating links

Alternating links, split or not, have elements of order two in integral Khovanov homology, except
the disjoint unions of connected sums of unknots and Hopf links.  Links are smooth parametrized
links in `ℝ³` up to isotopy.
-/

open scoped Manifold

namespace StandardForms.KhovanovTorsion

/-- **Alternating links have 2-torsion in Khovanov homology** (Shumakovitch), standard form.  Let
`L` be an oriented link in `ℝ³`, with any number of components and possibly split, that has an
alternating diagram.  A connected sum of unknots and Hopf links is either an unknot or a Hopf
chain, as unknotted summands may be left out.  If no splitting of `L` makes each part such a
connected sum, then some group `Kh^{i,j}(L)` over `ℤ` has an element of additive order exactly
`2`.  In particular this holds if `L` is split and some split component is no such
connected sum.

Catalogue: qt-thm-w-std-shumakovitch-nontrivial-alternating-knots-have-2
Convention: smooth links in `ℝ³` stand for tame links in `ℝ³` or `S³`; a connected sum of unknots and Hopf links is an unknot or a Hopf chain, unknotted summands left out; the empty link is the disjoint union of no links, so it is among the exceptions. -/
theorem exists_addOrderOf_eq_two_of_isAlternating_standard {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hA : L.IsAlternating) :
    ((¬∃ c : Fin n → Fin n, IsSplitAlong L c ∧
        ∀ a ∈ Set.range c, (∃ i, c ⁻¹' {a} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = c ⁻¹' {a} ∧ (L.sublink f).IsHopfChain) →
      ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2) ∧
    ((L.IsSplitLink ∧ ∃ (m : ℕ) (f : Fin m ↪ Fin n), IsSplitComponent L f ∧
          ¬(L.sublink f).IsHopfChain ∧
          ∀ i, Set.range f = {i} → ¬(L.component i).IsUnknot) →
      ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2) :=
  sorry

end StandardForms.KhovanovTorsion
