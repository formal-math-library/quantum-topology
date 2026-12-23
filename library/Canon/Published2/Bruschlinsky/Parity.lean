/-
Parities of winding numbers, and pairs of homomorphisms that lift to the Heisenberg group.
-/
import Canon.Topology.FibersOverCircle
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Parities of winding numbers and lifts to the Heisenberg group

A continuous map from a space `X` to the circle has a winding number along every loop of `X`.  The
parity of this number is a homomorphism from the fundamental group to `ℤ/2`, the class of the map
in `H¹(X; ℤ/2)`.  The cup product of two such classes vanishes exactly when the two homomorphisms
stand next to the diagonal of a homomorphism to the unitriangular matrices of size three.

## Main definitions

* `Published2.Bruschlinsky.parity x u`: the parity of the winding number along loops at `x`.
* `Published2.Bruschlinsky.LiftsToHeisenberg f g`: two homomorphisms to the additive group of a
  ring lift to its Heisenberg group.
* `Published2.Bruschlinsky.ParitiesLift u v`: the parities of two maps lift at every base point.
-/

noncomputable section

namespace Published2.Bruschlinsky

variable {X : Type*} [TopologicalSpace X]

/-- The **parity of the winding number** of a continuous map `u` from `X` to the circle: the
homomorphism `π₁(X, x) → ℤ/2` that sends the class of a loop `γ` to the number of times that
`u ∘ γ` winds around the circle, modulo two.  For a path connected space `X` it is the class of `u`
in `H¹(X; ℤ/2) = Hom(π₁(X, x), ℤ/2)`.

See more: standard notion (Friedl, Algebraic Topology I–VI, Proposition 75.18)
Convention: the group `ℤ/2` is written multiplicatively. -/
def parity (x : X) (u : C(X, Circle)) : FundamentalGroup X x →* Multiplicative (ZMod 2) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp
    ((Circle.windingNumber (u x)).comp (FundamentalGroup.map u x))

/-- Two homomorphisms `f` and `g` from a group `G` to the additive group of a ring `R` **lift to the
Heisenberg group** of `R`, the group of the upper triangular matrices of size three with ones on the
diagonal: some homomorphism from `G` to this group has `f` and `g` as its entries next to the
diagonal.  This means that the cup product of `f` and `g` in `H²(G; R)` vanishes.

See more: standard notion (Dwyer, Homology, Massey products and maps between groups, Theorem 2.4)
Convention: the additive group of `R` is written multiplicatively. -/
def LiftsToHeisenberg {G R : Type*} [Group G] [Ring R] (f g : G →* Multiplicative R) : Prop :=
  ∃ φ : G →* Matrix (Fin 3) (Fin 3) R, ∀ a, ∃ c,
    φ a = !![1, (f a).toAdd, c; 0, 1, (g a).toAdd; 0, 0, 1]

/-- The parities of two continuous maps `u` and `v` from `X` to the circle **lift to the Heisenberg
group** of the field with two elements: at every base point of `X` the homomorphisms to `ℤ/2` given
by the parities of the winding numbers of `u` and `v` are the entries next to the diagonal of a
homomorphism to the unitriangular matrices.  This means that the cup product of the classes of `u`
and `v` in `H²(X; ℤ/2)` vanishes.

See more: standard notion (Dwyer, Homology, Massey products and maps between groups, Theorem 2.4) -/
def ParitiesLift (u v : C(X, Circle)) : Prop :=
  ∀ x, LiftsToHeisenberg (parity x u) (parity x v)

end Published2.Bruschlinsky
