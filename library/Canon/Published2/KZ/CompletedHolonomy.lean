import Canon.GroupTheory.GroupAlgebraCompletion
import Canon.KZ.Holonomy
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The holonomy on the completed group algebra of loops

The holonomy of the Knizhnik–Zamolodchikov form is a homomorphism from the group of loops of `n`
distinct points of the plane to the completed algebra of horizontal chord diagrams. It takes the
powers of the augmentation ideal to series without terms of low degree, and so extends to the
completion of the group algebra at these powers.

## Main definition

* `Published2.KZ.IsCompletedHolonomy φ`: the homomorphism `φ` is this extension.

## See more

* T. Kohno, *Série de Poincaré–Koszul associée aux groupes de tresses pures*, Invent. Math. 82
  (1985).
-/

namespace Published2.KZ

open ChordDiagram.DrinfeldKohnoLieAlgebra Group.GroupAlgebraCompletion

/-- The homomorphism `φ` is the extension of the holonomy of the Knizhnik–Zamolodchikov form to the
completed group algebra of the loops of `n` distinct points of the plane. Its values are series of
horizontal chord diagrams on `n` strands, in the completed enveloping algebra of the
Drinfeld–Kohno Lie algebra. If `x` agrees with a finite sum `∑ c γ • γ` of piecewise smooth loops
modulo the power `m` of the augmentation ideal, then `φ x` agrees with the sum `∑ c γ • Z γ` of the
series of iterated integrals along them below degree `m`.

See more: cdm-vassiliev-book p.357; cdm-vassiliev-book p.358
Convention: the first loop of a product, and the earliest chord, stand on the left. -/
def IsCompletedHolonomy {n : ℕ} {p : TopCat.configurationSpace (Fin n) ℂ}
    (φ : Group.GroupAlgebraCompletion ℂ
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
      GradedCompletion (envelopingPart ℂ n)) : Prop :=
  ∀ (s : Finset {γ : Path p p // _root_.KZ.IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1})
    (c : Path p p → ℂ) (m : ℕ) (x),
    x - ∑ γ ∈ s, c γ • of ℂ _ (.single (.op (.fromPath (.mk γ.1))) 1) ∈ filtration ℂ _ m →
      φ x - ∑ γ ∈ s, c γ • _root_.KZ.holonomySeries n (fun t => (γ.1.extend t).1) ∈
        GradedCompletion.degreeGE (envelopingPart ℂ n) m

end Published2.KZ
