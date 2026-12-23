/-
Bridge presentations of links.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bridge presentations of links

A link is cut by a plane into arcs above and arcs below it. When the upper arcs project to disjoint
arcs of the plane, and the lower arcs as well, the link is recovered from these two families of
plane arcs.

## Main definitions

* `Published2.BridgePresentation n`: two families of `n` disjoint plane arcs with the same end
  points.
* `Published2.BridgePresentation.Presents D L`: the link `L` in space is presented by `D`.
-/

open unitInterval

namespace Published2

/-- A *bridge presentation* with `n` bridges: `n` disjoint arcs in the plane, the bridges, and `n`
disjoint arcs that run below them and have the same end points.

See more: dowlin-spectral-sequence-khovanov p.13
See more: scharlemann-thin-position p.4
Convention: the arcs are continuous and lie in the plane, not in the sphere; a bridge may meet the arcs below it in any set of points. -/
structure BridgePresentation (n : ℕ) where
  /-- The bridges. -/
  over : Fin n → I → ℂ
  /-- The arcs that run below the bridges. -/
  under : Fin n → I → ℂ
  continuous_over : ∀ i, Continuous (over i)
  continuous_under : ∀ i, Continuous (under i)
  /-- The bridges are disjoint arcs. -/
  injective_over : Function.Injective fun p : Fin n × I => over p.1 p.2
  /-- The other arcs are disjoint arcs. -/
  injective_under : Function.Injective fun p : Fin n × I => under p.1 p.2
  /-- Both families have the same end points. -/
  ends_eq : {z | ∃ i, z = over i 0 ∨ z = over i 1} = {z | ∃ i, z = under i 0 ∨ z = under i 1}

/-- The subset `L` of space is a link *presented* by `D`: it is obtained from the arcs of `D` by
raising the inner points of the bridges above the plane and lowering those of the other arcs below
it.

See more: dowlin-spectral-sequence-khovanov p.13
See more: scharlemann-thin-position p.5 -/
def BridgePresentation.Presents {n : ℕ} (D : BridgePresentation n)
    (L : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ h g : Fin n → I → ℝ, (∀ i, Continuous (h i) ∧ Continuous (g i)) ∧
    (∀ i, h i 0 = 0 ∧ h i 1 = 0 ∧ g i 0 = 0 ∧ g i 1 = 0) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 1, 0 < h i t ∧ g i t < 0) ∧
    L = {p | ∃ i t, p = !₂[(D.over i t).re, (D.over i t).im, h i t] ∨
      p = !₂[(D.under i t).re, (D.under i t).im, g i t]}

end Published2
