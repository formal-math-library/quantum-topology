/-
The class in the fundamental group of the fibre through the base point.
-/
import Canon.FundamentalGroup.FreeLoop

/-!
# The class of the fibre through the base point

A circle bundle, or a Seifert fibration, divides its total space into circles, the fibres. If the
base point of the fundamental group lies on a fibre, for instance because it is the point of a
section over a point of the base, then this fibre has a class in the fundamental group.

## Main definitions

* `Published3.Seifert.IsFibreClassAt p g`: the element `g` of the fundamental group is the class of
  the fibre of `p` through the base point.
-/

namespace Published3.Seifert

/-- The element `g` of the fundamental group of `N` at `x` is the **class of the fibre through `x`**
of the projection `p : N → B` of a circle bundle: there is a closed curve `γ` that starts at `x`,
runs once through the fibre `p ⁻¹ (p x)` and has the class `g`. If `σ` is a section of the bundle
and `x = σ b`, this is the class `h` of a regular fibre, based at a point of the section.

See more: wilkes-profinite-rigidity-seifert p.23
Convention: the fibre may be followed in either direction, so with `g` its inverse is a class of the fibre; `p` is any map, and there is such a class only if the fibre of `x` is a circle. -/
def IsFibreClassAt {N B : Type*} [TopologicalSpace N] (p : N → B) {x : N}
    (g : FundamentalGroup N x) : Prop :=
  ∃ (γ : C(Circle, N)) (h : x = γ 1), Function.Injective γ ∧ Set.range γ = p ⁻¹' {p x} ∧
    g = FundamentalGroup.fromPath (.mk ((FundamentalGroup.circleLoop γ).cast h h))

end Published3.Seifert
