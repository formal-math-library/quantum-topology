/-
The ribbon graph of a surgery presentation.
-/
import Canon.RibbonGraph.Diagram

/-!
# The ribbon graph of a surgery presentation

A surgery presentation of a ribbon graph in a 3-manifold is drawn as one ribbon diagram, the union
`L ∪ T` of a framed link `L`, on which the surgery is done, and of a ribbon graph `T`, which the
surgery carries to the graph of the manifold.  Without the annuli over `L` the diagram draws `T`.

## Main definition

* `Published2.RibbonPresentation.IsGraphPart Λ κ Λ₀`: the diagram `Λ₀` draws the ribbon graph of
  the presentation `Λ` with the annuli `κ i` over the link.
-/

open CategoryTheory RibbonGraphB

namespace Published2.RibbonPresentation

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {A B : Boundary C}

/-- The diagram `Λ₀` draws the **ribbon graph `T` of a surgery presentation**, whose link `L` and
graph `T` are drawn together by the diagram `Λ`, the components of `L` by the annuli `κ i`.  So
`Λ₀` has the ribbons of `Λ` other than the annuli `κ i`, with their directions, framings and
colours, and the coupons of `Λ`.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: a relation between diagrams, as it does not fix the numbers and parametrisations of the ribbons of `Λ₀`; the ribbons `κ i` are to be annuli; for a closed 3-manifold, the sources' case, the diagrams are closed. -/
def IsGraphPart (Λ : Diagram A B) (κ : Fin n → Fin Λ.graph.ribbons) (Λ₀ : Diagram A B) : Prop :=
  Λ₀.figure = ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2)

end Published2.RibbonPresentation
