import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The smash product of a bialgebra with a group

Let a group `Γ` act on a bialgebra `K` over `k` by bialgebra automorphisms. The smash product
`K # k[Γ]` is the bialgebra whose elements are the finite sums `∑ x_g g` with coefficients `x_g` in
`K`, with the multiplication `(x g) (y h) = x (g · y) g h` and the comultiplication of `K ⊗ k[Γ]`.

## Main definition

* `Published3.SmashProduct k K A Γ`: a bialgebra `A` as the smash product of `K` with `Γ`.
-/

namespace Published3

/-- A bialgebra `A` as the **smash product** `K # k[Γ]` of a bialgebra `K` with a group `Γ`: an
action of `Γ` on `K` by bialgebra automorphisms, a map of bialgebras `K → A` and a homomorphism of
`Γ` to the group-like elements of `A`, such that `g x = (g · x) g` in `A` for `g` in `Γ` and `x` in
`K`, and every element of `A` is in exactly one way a finite sum `∑ x_g g` with coefficients `x_g`
in `K`, so that `A` is a free left `K`-module with basis `Γ`.

See more: standard textbooks
Convention: `k` is a commutative ring and `Γ` any group, finite or not. A homomorphism of the group `Γ` to the monoid of bialgebra endomorphisms of `K` has automorphisms as values. The coefficients stand on the left of the group elements. -/
structure SmashProduct (k K A Γ : Type*) [CommRing k] [Ring K] [Bialgebra k K] [Ring A]
    [Bialgebra k A] [Group Γ] where
  /-- The action of the group on the first factor. -/
  action : Γ →* (K →ₐc[k] K)
  /-- The first factor in the smash product. -/
  incl : K →ₐc[k] A
  /-- The group in the smash product. -/
  elt : Γ →* GroupLike k A
  /-- The group elements commute past the first factor by the action. -/
  elt_mul_incl (g : Γ) (x : K) : (elt g : A) * incl x = incl (action g x) * (elt g : A)
  /-- Every element is a unique combination of the group elements with coefficients in `K`. -/
  bijective_sum : Function.Bijective fun f : Γ →₀ K => f.sum fun g x => incl x * (elt g : A)

end Published3
