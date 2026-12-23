/-
Two weeds from the classification of subfactors of small index.
-/
import Canon.Lemmas.Links2.PrincipalGraphPair.Levels
import Canon.PrincipalGraph.Pointed

/-!
# The weeds `C` and `F`

A weed is a finite pair of graphs that stands for all pairs that continue it, also with a longer
initial path. In the classification of the subfactors of small index some weeds have to be excluded
by hand. Both weeds here begin with a path of length three and a vertex of degree three, and they
are known up to depth seven.

## Main definitions

* `Published2.PrincipalGraphPair.weedC`
* `Published2.PrincipalGraphPair.weedF`
-/

namespace Published2.PrincipalGraphPair

open Published2.PointedGraph

/-- The first graph of the weed `C`. -/
def weedCPrincipal : PointedGraph (Fin 11) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 11 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (6, 8), (8, 9), (8, 10)]) 0

/-- The second graph of the weed `C`. -/
def weedCDual : PointedGraph (Fin 13) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 13 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (5, 7), (6, 8), (6, 9), (7, 10), (8, 11),
      (10, 12)]) 0

/-- The **weed `C`**. Even vertices are self-dual except for the vertices `9` and `10` of the second
graph, which are dual to each other; odd vertices of equal depth are dual in the order of their
numbers.

See more: amp-classification-subfactors-index p.66
See more: jones-morrison-snyder-index-5 p.32 -/
def weedC : PrincipalGraphPair (Fin 11) (Fin 13) :=
  ofLevel weedCPrincipal weedCDual
    (l := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 7, 7]) (m := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7])
    ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩
    (Sum.elim
      ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inl 5, .inr 6, .inr 7, .inl 8, .inr 11, .inr 12]
      ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 6, .inl 7, .inr 8, .inr 10, .inr 9,
        .inl 9, .inl 10])
    (by decide) (by decide) (by decide) (by decide)

/-- The first graph of the weed `F`. -/
def weedFPrincipal : PointedGraph (Fin 15) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 15 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (5, 7), (6, 8), (6, 9), (7, 10), (7, 11),
      (9, 12), (10, 13), (11, 14)]) 0

/-- The second graph of the weed `F`. -/
def weedFDual : PointedGraph (Fin 13) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 13 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (6, 8), (7, 9), (9, 10), (8, 11),
      (9, 12)]) 0

/-- The **weed `F`**, up to depth seven. Even vertices are self-dual except for the vertices `9` and
`10` of the first graph, which are dual to each other; odd vertices of equal depth are dual in the
order of their numbers.

See more: amp-classification-subfactors-index p.62
Convention: this is the truncation `F'` of the source. -/
def weedF : PrincipalGraphPair (Fin 15) (Fin 13) :=
  ofLevel weedFPrincipal weedFDual
    (l := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7])
    (m := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7])
    ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩
    (Sum.elim
      ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inl 5, .inr 6, .inr 7, .inl 8, .inl 10, .inl 9,
        .inl 11, .inr 10, .inr 11, .inr 12]
      ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 6, .inl 7, .inr 8, .inr 9, .inl 12,
        .inl 13, .inl 14])
    (by decide) (by decide) (by decide) (by decide)

end Published2.PrincipalGraphPair
