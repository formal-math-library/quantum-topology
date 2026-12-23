/-
The subsets of a complexified reflection arrangement complement given by the fundamental chamber.
-/
import Canon.Published3.Coxeter.Root
import Mathlib.Data.Matrix.Mul

/-!
# The fundamental chamber in the complement of a complexified reflection arrangement

A finite Coxeter group `W`, given by its Coxeter matrix, acts on the dual space `V*` of the vector
space with basis the simple roots `e_s`.  A root `β` has the hyperplane of the linear forms that
vanish on `β`, and the fundamental chamber `C` consists of the forms that are positive on the simple
roots.  A vector `x + iy` of the complexified space lies off the complexified hyperplanes when no
root vanishes on both `x` and `y`.  The chamber `C` gives two subsets of the set of these vectors:
an open set, whose translates by `W` cover it, and a fundamental domain for `W`.

## Main definitions

* `Published3.Coxeter.chamberStar M`: the open set of the fundamental chamber.
* `Published3.Coxeter.fundamentalDomain B`: the fundamental domain.
-/

namespace Published3.Coxeter

/-- The **open set of the fundamental chamber** `C` in the complement of the complexified reflection
arrangement: the vectors `x + iy` such that, for every hyperplane of the arrangement through `x`,
the vector `y` lies on the same side of it as `C`.  So a positive root that vanishes on `x` is
positive on `y`.

See more: standard textbooks
Convention: the Coxeter group is meant to be finite; for an infinite one `x` is not restricted to the Tits cone, and the set need not be open. The arrangement lies in the dual space `V*`, where a linear form is written by its values on the simple roots, and `x + iy` is written `(x, y)`. -/
def chamberStar {B : Type*} [Fintype B] (M : CoxeterMatrix B) : Set ((B → ℝ) × (B → ℝ)) :=
  {p | ∀ β ∈ rootSystem M, 0 ≤ β → p.1 ⬝ᵥ β = 0 → 0 < p.2 ⬝ᵥ β}

/-- The **fundamental domain** for the action of the Coxeter group on the complement of the
complexified reflection arrangement: the vectors `x + iy` such that `x` lies in the closure of the
fundamental chamber and `y` on the positive side of each wall of the chamber that contains `x`.

See more: standard textbooks
Convention: the Coxeter group is meant to be finite; for an infinite one `x` has to lie in the interior of the Tits cone as well. A linear form in the dual space `V*` is written by its values on the simple roots, so that the set depends on their index set `B` alone; `x + iy` is written `(x, y)`. -/
def fundamentalDomain (B : Type*) : Set ((B → ℝ) × (B → ℝ)) :=
  {p | ∀ s, 0 ≤ p.1 s ∧ (p.1 s = 0 → 0 < p.2 s)}

end Published3.Coxeter
