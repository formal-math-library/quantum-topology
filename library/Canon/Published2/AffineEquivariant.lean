/-
Maps that are equivariant for an affine action.
-/
import Mathlib.RepresentationTheory.Basic

/-!
# Maps that are equivariant for an affine action

Let a group `Γ` act on `M`, and let `V` be a representation of `Γ`. A cocycle `c` of `Γ` with values
in `V` changes the linear action on `V` to an action by affine maps. The equivariant maps from `M`
to `V` for this action represent the class of `c`: if `M` is the universal cover of a manifold with
group `Γ`, then the differential of such a map is a closed form on the manifold with values in the
flat bundle of `V`, and `c` records its periods.

## Main definitions

* `Published2.AffineEquivariant.IsEquivariant ρ c f`: the map `f` is equivariant for the affine
  action given by `ρ` and `c`.
-/

namespace Published2.AffineEquivariant

/-- Let the group `Γ` act on `M` and, by the representation `ρ`, on `V`, and let `c` be a cocycle of
`Γ` with values in `V`. A map `f` from `M` to `V` is **equivariant** for the affine action
`v ↦ ρ(g) v + c(g)` of `Γ` on `V` if `f(g p) = ρ(g) f(p) + c(g)` for all `g` in `Γ` and `p` in `M`.

See more: standard textbooks
Convention: any function `c` is allowed; if `M` has a point and `V` is a group, then the condition forces it to be a cocycle. -/
def IsEquivariant {k Γ M V : Type*} [Semiring k] [Monoid Γ] [MulAction Γ M] [AddCommMonoid V]
    [Module k V] (ρ : Representation k Γ V) (c : Γ → V) (f : M → V) : Prop :=
  ∀ (g : Γ) (p : M), f (g • p) = ρ g (f p) + c g

end Published2.AffineEquivariant
