/-
The simplicial set of homotopy coherent diagrams.
-/
import Canon.Published3.HomotopyCoherent.CoherentFunctor

/-!
# The simplicial set of homotopy coherent diagrams

The homotopy coherent diagrams of shape `J` in a simplicial category `C` are the vertices of a
simplicial set, whose edges are the homotopy coherent natural transformations.

## Main definitions

* `Published3.coherentDiagrams J C`: the simplicial set of the diagrams.
-/

universe v u v' u'

namespace Published3

open CategoryTheory

variable (J : Type u') [Category.{v'} J] (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The simplicial set of the **homotopy coherent diagrams** of shape `J` in the simplicial category
`C`: its `n`-simplices are the homotopy coherent diagrams of shape `J × [n]`, and a monotone map
`[m] → [n]` restricts them along the functor `J × [m] ⥤ J × [n]`.

Original citation: Riehl (2014), Categorical homotopy theory, p.247.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Definition I.3.7, Corollary II.2.6(ii);
Riehl, Homotopical categories, arXiv:1904.00886, Definition 7.2.1
Convention: the mapping spaces of `C` need not be Kan complexes. -/
def coherentDiagrams : SSet.{max u' v' u v} where
  obj n := CoherentFunctor (J × Fin (n.unop.len + 1)) C
  map θ := ↾fun F => F.restrict ((𝟭 J).prod θ.unop.toOrderHom.monotone.functor)

end Published3
