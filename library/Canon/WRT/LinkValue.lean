/-
The invariant of Reshetikhin and Turaev of a framed link in the 3-sphere.
-/
import Canon.WRT.Bracket
import Canon.Diagram.FramedDiagram

/-!
# The invariant of Reshetikhin and Turaev of a framed link

The `sl₂` invariant `τ_ζ` at a root of unity is defined for a framed link in the 3-sphere by a
formula on a diagram of the link.  That the number does not depend on the diagram is a theorem;
the definition here is therefore a relation: a number is a value of the invariant when the formula
gives it on some diagram.

## Main definitions

* `WRT.IsLinkValue r A L τ`: the number `τ` is a value of the invariant of level `r` of the framed
  link `L` in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

/-- The number `τ` is a value of the invariant `τ_ζ(L)` of Reshetikhin and Turaev, of level `r`,
of the framed link `L` in the 3-sphere, where `A` is the variable of the Kauffman bracket.

For `r = 1`, the case `ζ = 1` of the source, the only value is `1`.  For `r ≥ 2` the values are
the numbers `I(L) / (I(U₊) ^ σ₊ * I(U₋) ^ σ₋)` computed by `WRT.diagramInvariant A r` on the
diagrams of `L`: the oriented codes `(D, o)` of diagrams of the link of `L`, with the framings of
`L` written on their components.

See more: habiro-unified-wrt p.37
Convention: a relation, as independence of the diagram is a theorem; `A` is the Kauffman bracket variable, the source's `ζ^{1/4}` being `-A` and its `ζ` being `A⁴`; `r = 1` stands for `ζ = 1`, `r = 0` has no value; for `r ≥ 2` any unit `A` is allowed, the source's being the primitive `4r`-th roots of unity. -/
def IsLinkValue {n : ℕ} (r : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (τ : ℂ) : Prop :=
  (r = 1 ∧ τ = 1) ∨
    (2 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L ∧ τ = diagramInvariant A r D o f)

end WRT
