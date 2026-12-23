import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Canon.Published2.CharacterValuation.Order

/-!
# The valuation of a real character on the division closure of a group ring

A real character `φ` of a group `G` extends to the division ring that the group ring `K[G]`
generates in a division ring `D`: the value of an element `z⁻¹ * y` is the order of `y` minus the
order of `z`. This is a valuation when the homomorphism from `K[G]` to `D` is strongly Hughes-free.

## Main definition

* `Published2.CharacterValuation.valuation f φ`: the valuation.

## See more

* D. Kielak, *The Bieri–Neumann–Strebel invariants via Newton polytopes*, Invent. Math. 219 (2020).
-/

namespace Published2.CharacterValuation

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]

/-- The valuation that a real character `φ` of `G` induces, for a strongly Hughes-free homomorphism
`f` from the group ring `K[G]` to a division ring `D`. If `z` has the order `t` and `z * x` the
order `s`, then the value of `x` is `s - t`. Zero, and the elements outside the division closure of
`K[G]`, have the value `⊤`.

See more: standard textbooks
Convention: a larger value means a smaller element, so that `g` has the value `φ g`. If `f` is not strongly Hughes-free, there can be several differences `s - t`, and the infimum is taken. -/
noncomputable def valuation (f : MonoidAlgebra K G →+* D) (φ : G →* Multiplicative ℝ) (x : D) :
    WithTop ℝ :=
  sInf {v | ∃ z s t, HasOrder f φ (z * x) s ∧ HasOrder f φ z t ∧ v = (s - t : ℝ)}

end Published2.CharacterValuation
