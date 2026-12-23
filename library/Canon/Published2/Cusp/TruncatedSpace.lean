/-
The lift of a truncated hyperbolic 3-manifold to hyperbolic space.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Hyperbolic space without the translates of horoballs

A hyperbolic 3-manifold `H³/Γ` is truncated by removing horoball neighbourhoods of its cusps.  In
hyperbolic space this removes all translates of the horoballs under the group `Γ`.

## Main definition

* `Published2.Cusp.truncatedSpace Γ B`: the points of hyperbolic space outside all translates of the
  horoballs `B i`.
-/

open Hyperbolic

namespace Published2.Cusp

/-- The **truncated hyperbolic space**: the points of `H³` that lie in no translate `γ '' B i` of the
horoballs `B i` by an element `γ` of the group `Γ` of isometries.  If the `B i` are open horoballs
that cover disjoint embedded neighbourhoods of the cusps of `H³/Γ`, this is the preimage of the
truncated manifold, the complement of these neighbourhoods.

See more: standard textbooks
Convention: the horoballs may be open, and then their horospheres remain in the truncated space, or closed; one horoball is given for each cusp, not one for each of its lifts. -/
def truncatedSpace (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {ι : Type*}
    (B : ι → Set UpperHalfSpace) : Set UpperHalfSpace :=
  {p | ∀ γ ∈ Γ, ∀ i, p ∉ γ '' B i}

end Published2.Cusp
