/-
The three-variable Kauffman bracket of a virtual link diagram.
-/
import Canon.Virtual.LinkDiagram
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# The Kauffman bracket of a virtual link diagram in three variables

## Main definitions

* `Virtual.LinkDiagram.bracketABd`: the state sum `[D](A, B, d)`.
-/

namespace Virtual.LinkDiagram

open AddMonoidAlgebra in
/-- The Kauffman bracket `[D](A, B, d)`: the sum over the states of `A ^ α * B ^ β * d ^ (δ - 1)`,
where `α` and `β` count the classical crossings with the `A`- and the `B`-smoothing and `δ` is
the number of closed curves of the state.  It is a polynomial in `A`, `B` and a Laurent polynomial
in `d`: the exponents `((a, b), j)` stand for `A ^ a * B ^ b * d ^ j`.

See more: Chmutov and Pak, The Kauffman bracket of virtual links and the Bollobás–Riordan polynomial, the bracket [D](A,B,d) of Section 1
Convention: `A`, `B`, `d` are independent and states carry no labels, unlike the arrow bracket. One circle has the value `1`, hence `d ^ (δ - 1)`. So `d` times it, at `B = A⁻¹` and `d = -A² - A⁻²`, is the bracket with weight `d ^ δ` that is `1` on the empty diagram, whose value here is `d⁻¹`. -/
noncomputable def bracketABd (D : LinkDiagram) : AddMonoidAlgebra ℤ ((ℕ × ℕ) × ℤ) :=
  ∑ s : D.State,
    single (((Finset.univ.filter fun c => s c = false).card,
        (Finset.univ.filter fun c => s c = true).card), (D.numCircles s : ℤ) - 1) 1

end Virtual.LinkDiagram
