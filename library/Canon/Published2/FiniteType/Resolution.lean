/-
Resolutions of the double points of a singular link, after Habiro, Claspers and finite type
invariants of links, §6.1.
-/
import Canon.Clasper.SingularLink
import Canon.Knot.FiniteType

/-!
# Resolutions of a singular link

A double point of a singular link in an oriented 3-manifold can be removed in two ways: one of
the two branches is pushed off the other to one side or to the other, which leaves a positive or
a negative crossing.  A resolution of a singular link removes every double point, each with a
prescribed sign.

## Main definitions

* `Published2.FiniteType.IsResolvingFamily o γ ε F`: the smooth one-parameter family `F` starts
  at the singular link `γ`, consists of links at positive times, and opens every double point to
  a crossing of the sign given by `ε`.
* `Published2.FiniteType.IsResolution o γ ε L`: the link `L` is equivalent to the singular link
  `γ` with every double point replaced by a crossing of the sign given by `ε`.
-/

namespace Published2.FiniteType

open scoped Manifold ContDiff
open Clasper Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

/-- The smooth family `F s`, `s ∈ ℝ`, of systems of arcs and closed curves in the oriented
3-manifold `(M, o)` **resolves the singular link** `γ` with the signs `ε`: it is `γ` at the time
`0`, it is a link of the pattern of `γ` at every time `s > 0`, and it opens each double point `p`
of `γ` at non-zero speed to a crossing of the sign `ε p`.

The sign is read at the time `0`.  Let the points `x` and `y` of the parametrising curves be sent
to `p` by `γ`.  The velocity of `γ` at `x`, the velocity of `γ` at `y` and the velocity with which
the point `x` moves away from the point `y` form a basis of the tangent space at `p`, positively
oriented if `ε p = 1` and negatively oriented if `ε p = -1`.  It does not matter which of the two
points is called `x`.

See more: standard textbooks
Convention: a crossing is positive if the direction of the over strand, the direction of the under strand and the vector from the under to the over strand form a positively oriented basis; at negative times the family is not restricted otherwise. -/
structure IsResolvingFamily (o : Manifold.Orientation I M) (γ : SingularLink I M P c)
    (ε : γ.doublePoints → ℤˣ) (F : ℝ → CurveParam a c → M) : Prop where
  /-- The arcs depend smoothly on the time and the parameter of the arc together. -/
  arc_contMDiff : ∀ i : Fin a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) I ∞
    fun p : ℝ × Icc (0 : ℝ) 1 => F p.1 (Sum.inl (i, p.2))
  /-- The closed curves depend smoothly on the time and the parameter of the curve together. -/
  circle_contMDiff : ∀ j : Fin c, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
    fun p : ℝ × ℝ => F p.1 (Sum.inr (j, p.2))
  /-- The members are systems of closed curves: parameters standing for the same point of a circle
  have the same image. -/
  apply_eq_of_sameParam : ∀ s x y, SameParam x y → F s x = F s y
  /-- The family starts at the singular link. -/
  apply_zero : F 0 = γ.curves
  /-- At positive times the family consists of links of the same pattern. -/
  exists_link : ∀ s, 0 < s → ∃ L : Link I M P c, L.curves = F s
  /-- Every double point is opened to a crossing of the prescribed sign. -/
  isPositiveFrame : ∀ (p : γ.doublePoints) (x y : CurveParam a c), ¬ SameParam x y →
    γ.curves x = p → γ.curves y = p →
    IsPositiveFrame o (p : M) ![velocity I γ.curves x, velocity I γ.curves y,
      ε p • (Knot.velocity I (fun s => F s x) 0 - Knot.velocity I (fun s => F s y) 0)]

/-- The link `L` is a **resolution of the singular link** `γ` with the signs `ε`: up to
equivalence of links, that is up to ambient isotopy relative to the end points, `L` is obtained
from `γ` by replacing every double point `p` with a crossing of the sign `ε p`.

See more: habiro-claspers p.46
See more: cdm-vassiliev-book p.73
Convention: the double points are replaced by crossings along a smooth family that starts at the singular link; the resolution is the member of the family at the time 1. -/
def IsResolution (o : Manifold.Orientation I M) (γ : SingularLink I M P c)
    (ε : γ.doublePoints → ℤˣ) (L : Link I M P c) : Prop :=
  ∃ (F : ℝ → CurveParam a c → M) (L' : Link I M P c),
    IsResolvingFamily o γ ε F ∧ L'.curves = F 1 ∧ L'.Equivalent L

end Published2.FiniteType
