import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

/-!
# Balanced edge weights

Let finitely many triangles, indexed by `F`, have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, as for the faces of an ideal triangulation. An integer weight
`k : E → ℤ` on the edges is balanced when the three sides of every triangle carry weights of even
sum. Balanced weights are the exponents of the monomials that span the square root
Chekhov–Fock algebra.

## Main definitions

* `Surface.balancedExponents side`: the additive group of balanced weights.
-/

namespace Surface

variable {F E : Type*}

/-- The *balanced* exponents of a labelling `side : F → Fin 3 → E` of the sides of triangles by
edges: the integer weights `k : E → ℤ` such that, for every triangle `f`, the weights of its three
sides add up to an even number. An edge that is two sides of the same triangle is counted twice
in the sum for that triangle. The balanced weights form an additive subgroup of `E → ℤ`.

A monomial `Z₁ ^ k₁ * ⋯ * Zₙ ^ kₙ` in generators indexed by the edges is called balanced when its
exponent `k` is.

See more: bonahon-wong-quantum-traces p.8 -/
def balancedExponents (side : F → Fin 3 → E) : AddSubgroup (E → ℤ) where
  carrier := {k | ∀ f, Even (k (side f 0) + k (side f 1) + k (side f 2))}
  add_mem' := fun {a b} ha hb f => by
    refine (iff_of_eq (congrArg Even ?_)).mpr ((ha f).add (hb f))
    simp only [Pi.add_apply]
    abel
  zero_mem' := fun f => by
    simp only [Pi.zero_apply, add_zero]
    exact Even.zero
  neg_mem' := fun {a} ha f => by
    refine (iff_of_eq (congrArg Even ?_)).mpr (ha f).neg
    simp only [Pi.neg_apply]
    abel

end Surface
