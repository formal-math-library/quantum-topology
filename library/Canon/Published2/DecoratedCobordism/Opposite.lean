/-
The opposite of a decorated cobordism.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Published2.Bordism.OrientationReversal
import Canon.Published2.DecoratedSurface.Opposite

/-!
# The opposite of a decorated cobordism

When the orientation of a decorated cobordism is reversed, the orientations of its two ends are
reversed as well, and the ribbons of its graph run in the opposite directions. Their framings stay.

## Main definitions

* `Published2.DecoratedCobordism.IsOpposite M N`: the decorated cobordism `N` is the opposite of the
  decorated cobordism `M`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.DecoratedCobordism

open AlgebraicTopology DecoratedSurface

variable {r : ℕ} [NeZero r] {S S' : CGP.DecoratedSurface r}

/-- The decorated cobordism `N` is the **opposite** of the decorated cobordism `M` from `S` to `S'`,
whose ribbon graph has no coupons. It goes from the opposite of `S` to the opposite of `S'`, and a
diffeomorphism of the manifold of `M` onto that of `N`

* reverses the orientation and respects the two ends with their collars;
* carries the ribbons of `M` onto those of `N`, with the same colours and framings and the opposite
  directions;
* pulls the cohomology class of `N` back to that of `M`.

The integer of `N` is minus that of `M`.

See more: bcgp-non-semisimple-tqft p.42
See more: bcgp-non-semisimple-tqft p.27
Convention: `N` is determined up to diffeomorphism, so this is a relation; graphs with coupons are left out, as the source chooses new colours for the coupons; the integer changes its sign like a signature. -/
def IsOpposite (M : CGP.DecoratedCobordism S S')
    (N : CGP.DecoratedCobordism (opposite S) (opposite S')) : Prop :=
  M.graph.figure.2 = ∅ ∧
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier,
    CGP.IsBordismEquiv (Bordism.orientationReversal M.toBordismB) N.toBordismB ψ ∧
    N.graph.figure = ((fun z ↦ ⟨ψ z.1, -mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩) '' M.graph.figure.1, ∅) ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      M.cohomologyClass N.cohomologyClass ∧
    N.weight = -M.weight

end Published2.DecoratedCobordism

end
