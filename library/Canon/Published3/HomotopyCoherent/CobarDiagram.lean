import Canon.Lemmas.HigherCat.CobarResolution

/-!
# The cobar construction of a diagram of simplicial sets

The two-sided cobar construction `C(G, D, F)` of two diagrams of simplicial sets on a small category
`D` is the simplicial set of the homotopy coherent natural transformations from `G` to `F`. With the
representable diagrams in the place of `G` it is a diagram on `D` again, which replaces `F`: natural
transformations into it are the homotopy coherent natural transformations into `F`.

## Main definitions

* `Published3.cobarDiagram D`: the functor `F ↦ C(D, D, F)`.
* `Published3.cobarDiagram.unit D`: the natural transformation `F ⟶ C(D, D, F)`.
-/

universe u

open CategoryTheory HigherCat

namespace Published3

variable (D : Type) [SmallCategory D]

/-- The **cobar construction** `C(D, D, F)` of a diagram `F` of simplicial sets on a small category
`D`, as a functor of `F`. It is the diagram that sends an object `d` to the simplicial set
`C(D(d, -), D, F)` of the homotopy coherent natural transformations from the representable diagram
`D(d, -)` to `F`: for every arrow `d ⟶ d₀` and every chain `d₀ ⟶ ⋯ ⟶ dₙ` a simplex of dimension `n`
in `F dₙ`, or a family of such simplices, compatible with faces and degeneracies of chains.

Original citation: Riehl (2014), Categorical homotopy theory, p.65.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 19.5 and 19.6; Dugger, A primer on homotopy colimits, 11
Original citation: Riehl (2014), Categorical homotopy theory, p.72.
See more: Cordier, Porter, Homotopy coherent category theory, §3, Example 3 after Proposition 3.2;
Proposition 3.4(i)
Convention: the case of simplicial sets, with their mapping spaces as cotensors, and of a category `D` whose objects and arrows form small sets. -/
def cobarDiagram : (D ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u} where
  obj F := cobar F
  map β := cobar.map β
  map_id F := cobar.map_id F
  map_comp β γ := cobar.map_comp β γ

/-- The **coaugmentation** `F ⟶ C(D, D, F)` of the cobar construction: a simplex `x` of `F d` goes
to the family that has on an arrow `p : d ⟶ d₀` and a chain `d₀ ⟶ ⋯ ⟶ dₙ` the constant value, the
image of `x` under the composite arrow `d ⟶ dₙ`.

Original citation: Riehl (2014), Categorical homotopy theory, p.72.
See more: Cordier, Porter, Homotopy coherent category theory, §3, Example 3 after Proposition 3.2;
Proposition 3.4(i) -/
def cobarDiagram.unit : 𝟭 (D ⥤ SSet.{u}) ⟶ cobarDiagram D where
  app F := cobar.unit F
  naturality _ _ β := (cobar.unit_map β).symm

end Published3
