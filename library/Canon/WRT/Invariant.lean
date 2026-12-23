/-
The invariant of Witten, Reshetikhin and Turaev of closed oriented 3-manifolds.
-/
import Canon.WRT.LinkValue
import Canon.Kirby.Surgery

/-!
# The invariant of Witten, Reshetikhin and Turaev

The `sl₂` invariant `τ_ζ` at a root of unity of a closed oriented 3-manifold is the invariant
`τ_ζ(L)` of a framed link `L` in the 3-sphere on which surgery gives the manifold.  That framed
links with the same surgery manifold have the same number is a theorem; the definition here is
therefore a relation: a number is a value of the invariant of the manifold when it is a value of
some framed link on which surgery gives the manifold.

## Main definitions

* `WRT.IsSurgeryDiagram D o f M oM`: the framed diagram `(D, f)` is a diagram of a framed link on
  which surgery gives the oriented manifold `(M, oM)`.
* `WRT.IsValue r A M o τ`: the number `τ` is a value of the invariant of level `r` of the
  oriented 3-manifold `(M, o)`.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The framed link diagram `(D, f)`, with the orientation `o` of the code, is a surgery diagram
of the oriented manifold `(M, oM)`: it is a diagram of a framed link in the 3-sphere on which
surgery gives `(M, oM)`. -/
def IsSurgeryDiagram (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (oM : Manifold.Orientation I M) : Prop :=
  ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    D.IsFramedDiagramOfSphere o f L ∧ Kirby.IsSurgery L M oM

/-- The number `τ` is a value of the invariant `τ_ζ(M)` of Witten, Reshetikhin and Turaev, of
level `r`, of the oriented 3-manifold `(M, o)`, where `A` is the variable of the Kauffman bracket:
`τ` is a value of `τ_ζ(L)` for a framed link `L` in the 3-sphere on which surgery gives `(M, o)`.

See more: habiro-unified-wrt p.37
See more: habiro-unified-wrt p.36
Convention: a relation, as independence of the link is a theorem; the 3-sphere has the value `1`; `A` is the Kauffman bracket variable, the source's `ζ^{1/4}` being `-A`; `r = 1` is `ζ = 1`, `r = 0` has no value; for `r ≥ 2` any unit `A` is allowed; only results of surgery have a value, also for `r = 1`. -/
def IsValue (r : ℕ) (A : ℂˣ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (τ : ℂ) : Prop :=
  ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    Kirby.IsSurgery L M o ∧ IsLinkValue r A L τ

end WRT
