/-
Strictly natural maps of homotopy coherent diagrams and their maps of homotopy colimits.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimMap

/-!
# Maps of homotopy colimits

A strictly natural map of homotopy coherent diagrams of pointed spaces is a family of pointed maps
that commutes with the maps of all the sequences of composable morphisms. It induces a map of the
homotopy colimits, and a homeomorphism if all its maps are homeomorphisms.

## Main definitions

* `Published3.CoherentDiagramMap F G`: the strictly natural maps from `F` to `G`.
* `Published3.hocolimMap φ`: the map of homotopy colimits that `φ` induces.
* `Published3.hocolimHomeomorph φ hφ`: the same map, if the maps of `φ` are homeomorphisms.
-/

universe v u w w'

open CategoryTheory HomotopyCoherentDiagram

namespace Published3

variable {C : Type u} [Category.{v} C] {X : C → Type w} {X' : C → Type w'}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}

/-- A **strictly natural map** from the homotopy coherent diagram `F` of pointed spaces to the
homotopy coherent diagram `G` on the same category: a continuous map `F c → G c` for every object
`c` that preserves the base point, such that these maps commute with the maps of the two diagrams
for every sequence of composable morphisms and at all parameters.

Original citation: Vogt, Homotopy limits and colimits.
See more: standard notion (homomorphisms of homotopy coherent diagrams, as in Riehl, Homotopical categories:
from model categories to (∞,1)-categories, arXiv:1904.00886 (after Vogt, 1973)) -/
abbrev CoherentDiagramMap (F : HomotopyCoherentDiagram X pt)
    (G : HomotopyCoherentDiagram X' pt') :=
  StrictMap F G

variable {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}

/-- **The map of homotopy colimits** that a strictly natural map `φ` of homotopy coherent diagrams
induces: the point `(fₙ, …, f₁; t₁, …, tₙ; a)` of the homotopy colimit of `F` goes to the point
`(fₙ, …, f₁; t₁, …, tₙ; φ a)` of that of `G`.

See more: lawson-lipshitz-sarkar-burnside p.28 -/
def hocolimMap (φ : CoherentDiagramMap F G) : C((Hocolim F).right, (Hocolim G).right) :=
  Hocolim.map φ

/-- **The homeomorphism of homotopy colimits** that a strictly natural map `φ` of homotopy coherent
diagrams induces when it consists of homeomorphisms.

See more: lawson-lipshitz-sarkar-burnside p.28 -/
noncomputable def hocolimHomeomorph (φ : CoherentDiagramMap F G)
    (hφ : ∀ c, IsHomeomorph (φ.toFun c)) : (Hocolim F).right ≃ₜ (Hocolim G).right :=
  Hocolim.homeomorph F G (fun c => (hφ c).homeomorph) φ.map_pt φ.map_map

end Published3
