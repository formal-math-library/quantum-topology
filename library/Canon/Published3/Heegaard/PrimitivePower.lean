/-
Closed curves that represent powers of primitive elements.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.GroupTheory.PrimitiveElement

/-!
# Powers of primitive elements

A curve on the boundary of a handlebody is primitive if it represents a primitive element of the
free fundamental group of the handlebody.  More generally it may represent a power of one.  If a
curve on a Heegaard surface of genus two is primitive for one handlebody and such a power for the
other, the surgery along the slope of the surface is a connected sum of lens spaces.

## Main definitions

* `Published3.IsPrimitivePower γ k`: the closed curve `γ` represents the `k`-th power of a primitive
  element.
-/

namespace Published3

/-- The closed curve `γ` in the space `X`, in the intended use a handlebody with the curve on its
boundary, represents the **`k`-th power of a primitive element**: the fundamental group of `X` is
free and one of its free bases has a member `g` such that `γ` is freely homotopic to `g ^ k`.

See more: moriah-boundary-primitive-manifolds p.7
Convention: the primitive curves of the source are the case `k = 1`. -/
def IsPrimitivePower {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) (k : ℤ) : Prop :=
  ∃ g : FundamentalGroup X (γ 1), IsFreeGroup.IsPrimitiveElement g ∧
    FundamentalGroup.RepresentsLoop (g ^ k) γ

end Published3
