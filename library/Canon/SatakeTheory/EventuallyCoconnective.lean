import Canon.InfinityCat.TStructure

/-!
# Eventually coconnective objects

An object of a stable infinity-category with a t-structure is eventually coconnective, or bounded
below, when its cohomology vanishes in all degrees below some bound.

## Main definitions

* `SatakeTheory.IsEventuallyCoconnective`: the object is bounded below.
-/

universe u

open Simplicial InfinityCat

namespace SatakeTheory

/-- The object `x` is eventually coconnective, or bounded below, for the t-structure with connective
part `P`: for some natural number `n` it lies in the cohomological degrees at least `-n`, that is, it
is the `n`-th shift of a coconnective object.

See more: gaitsgory-rozenblyum-vol1 p.50
Convention: cohomological degrees at least `-n` are homological degrees at most `n`; the t-structure is given by its connective part, the coconnective part being the right orthogonal; any class of objects of any simplicial set is allowed for `P`. -/
def IsEventuallyCoconnective {C : SSet.{u}} (P : Set (C _⦋0⦌)) (x : C _⦋0⦌) : Prop :=
  ∃ n : ℕ, x ∈ coconnectiveUpTo C (rightOrthogonal C P) n

end SatakeTheory
