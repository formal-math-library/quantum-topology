import Canon.Khovanov.Basic
import Canon.Khovanov.Odd.ChainGroup
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# The standard basis of the odd Khovanov chain group

The chain group of odd Khovanov homology is the sum, over the resolutions of a diagram, of the
exterior algebras on their circles.  Once the circles of each resolution are put in an order, the
wedge products of increasing families of circles form a basis.  Such a family is the same as an
enhanced state, that is, a resolution whose circles are labelled `1` or `x`: the circles labelled
`x` are multiplied.

## Main definitions

* `Published3.OddKhovanov.chainBasis R D`: the standard basis of the chain group, indexed by the
  enhanced states.
-/

noncomputable section

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov KhovanovB Module

universe u

/-- Enhanced states as pairs of a state and a set of its circles: those labelled `x`. -/
def circleSetEquiv (D : PD) : (Σ s : D.State, Finset (D.Circle s)) ≃ EnhancedState D where
  toFun p := ⟨p.1, fun C => decide (C ∈ p.2)⟩
  invFun x := ⟨x.state, Finset.univ.filter fun C => x.label C = true⟩
  left_inv p := by simp
  right_inv x := by simp

/-- The standard basis of the odd Khovanov chain group `C(D) = ⨁ₛ Λ* V(D_s)`, for an order of the
circles of every resolution `D_s`.  It is indexed by the enhanced states of `D`.  The basis element
of an enhanced state with state `s` lies in the summand of `s`; it is the wedge product, in
increasing order, of the circles of `D_s` with the label `x`, and it is `1` if there are none.

See more: standard notion (Stacks Project, Tag 00DM: the basis of an exterior algebra formed by the increasing
products of basis vectors)
Convention: the label `x` (`true`) marks the factors of the product, so that the enhanced states with `k` circles labelled `x` at `s` give a basis of the `k`-th exterior power; the order of the circles is arbitrary, and another order changes the basis elements by signs only. -/
def chainBasis (R : Type u) [CommRing R] (D : PD) [∀ s : D.State, LinearOrder (D.Circle s)] :
    Basis (EnhancedState D) R (ChainGroup R D) :=
  (Pi.basis fun s : D.State =>
    (Finsupp.basisSingleOne : Basis (D.Circle s) R (D.Circle s →₀ R)).ExteriorAlgebra).reindex
      (circleSetEquiv D)

end Published3.OddKhovanov
