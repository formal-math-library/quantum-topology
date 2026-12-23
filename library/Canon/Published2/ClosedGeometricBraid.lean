/-
The conjugacy class of braids of a closed braid in the solid torus.
-/
import Canon.Agreement.Braid.ArtinPresentation
import Canon.FundamentalGroup.FreeLoop

/-!
# The conjugacy class of a closed braid

A closed braid in the open solid torus `S¹ × ℂ` is a closed curve, or several of them, that meets
every slice `{z} × ℂ` in the same number `n` of points; these are the closed braids
`Published3.ClosedBraid n`.  When the point `z` runs once around the circle, the `n` points of the
slice run through a closed curve of the space of the subsets of `ℂ` with `n` elements.  Its
fundamental group is the braid group, so a closed braid has a conjugacy class of braids.

## Main definition

* `Published2.ClosedGeometricBraid.Represents Y β`: the braid `β` is in the conjugacy class of the
  closed braid with the strands `Y a`.
-/

open Braid RefAgreement.Braid

namespace Published2.ClosedGeometricBraid

/-- The braid `β` on `n` strands is in **the conjugacy class of the closed braid** with the strands
`Y a`.  When the angle `θ` makes one turn, the points `Y a θ` run through a closed curve of the
space of the subsets of `ℂ` with `n` elements; it is freely homotopic to a loop at the subset
`{1, …, n}` whose class corresponds to `β` under the isomorphism of the braid group with the
fundamental group.

See more: rudolph-algebraic-functions-closed p.4
Convention: the generators of the braid group are the counterclockwise half turns of neighbouring points, and in a product the left factor is run first; the strands are only continuous, and no strands are at the same point. -/
def Represents {n : ℕ} (Y : Fin n → ℝ → ℂ) (β : BraidGroup n) : Prop :=
  ∃ (e : BraidGroup n ≃* ConfigBraidGroup n)
    (γ : C(Circle, UnorderedConfigurationSpace (Fin n) ℂ)),
    IsHalfTwistIso e ∧ FundamentalGroup.RepresentsLoop (e β).unop γ ∧
      ∀ θ : ℝ, ∃ h : Function.Injective fun a => Y a θ,
        γ (Circle.exp θ) = UnorderedConfigurationSpace.mk ⟨fun a => Y a θ, h⟩

end Published2.ClosedGeometricBraid
