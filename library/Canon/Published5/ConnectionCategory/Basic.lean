import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Published5.OpenStringBimodule
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The category of connections

## Main definitions

* `Published5.ConnectionCategory`: the category of the connections from a graph to itself.
* `Published5.ConnectionCategory.toSector`: the functor from connections to bimodules.
-/

open CategoryTheory

noncomputable section

namespace Published5

open VonNeumannAlgebra

variable {K : PointedGraph}

variable (K) in
/-- The category of the connections from a graph to itself. The morphisms between two connections
are the maps of their bimodules over the string algebra of the graph.

Original citation: Evans, Kawahigashi, Quantum Symmetries on Operator Algebras.
See more: Kawahigashi, A remark on matrix product operator algebras, anyons and subfactors,
arXiv:1907.12169, Section 2 -/
abbrev ConnectionCategory : Type 1 :=
  InducedCategory (EndMonoidal (BimoduleBicategory.of K.standardForm))
    (Connection.toBimodule (K := K) (L := K))

instance : Category (ConnectionCategory K) := inferInstance

namespace ConnectionCategory

variable (K) in
/-- The functor that sends a connection to its bimodule over the string algebra.

Original citation: Evans, Kawahigashi, Quantum Symmetries on Operator Algebras.
See more: Kawahigashi, A remark on matrix product operator algebras, anyons and subfactors,
arXiv:1907.12169, Section 2 -/
def toSector : ConnectionCategory K ⥤ EndMonoidal (BimoduleBicategory.of K.standardForm) :=
  inducedFunctor _

end ConnectionCategory

end Published5
