import Mathlib.Data.Real.Basic
import Canon.Published2.HughesFree

/-!
# The order of an element with respect to a real character

Let `f` be a homomorphism from the group ring `K[G]` to a division ring `D`, and `φ` a character of
`G` with values in the real numbers. Its kernel `N` has a division closure `D_N` in `D`, and the
finite sums of products `d * g` with `d` in `D_N` form a ring, graded by the values `φ g`.

## Main definition

* `Published2.CharacterValuation.HasOrder f φ y s`: the element `y` of this ring has the order `s`.
-/

namespace Published2.CharacterValuation

open HughesFree (divisionClosure)

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]

/-- The element `y` of the division ring `D` has the order `s` with respect to the real character
`φ` of `G`: it is the sum of a term of degree `s` that is not zero and of finitely many terms of
higher degree. Here a term of degree `φ g` is a product `d * g` of an element `g` of `G` and an
element `d` of the division closure of the kernel of `φ`.

See more: standard textbooks -/
def HasOrder (f : MonoidAlgebra K G →+* D) (φ : G →* Multiplicative ℝ) (y : D) (s : ℝ) : Prop :=
  ∃ d ∈ divisionClosure f φ.ker, d ≠ 0 ∧ ∃ g, φ g = .ofAdd s ∧
    y - d * f (.single g 1) ∈ AddSubgroup.closure
      {a | ∃ d ∈ divisionClosure f φ.ker, ∃ g, .ofAdd s < φ g ∧ a = d * f (.single g 1)}

end Published2.CharacterValuation
