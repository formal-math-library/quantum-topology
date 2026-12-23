import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The 4-partite graph of a pair of principal graphs with its dimensions

## Main definitions

* `Published2.PrincipalGraphPair.perronFourGraphs`: the 4-partite graph of a finite pair, weighted
  by the Perron–Frobenius vectors of its two graphs.
-/

namespace Published2.PrincipalGraphPair

variable {V W : Type} [Fintype V] [Fintype W] (P : PrincipalGraphPair V W)

/-- Ocneanu's 4-partite graph of a finite pair of principal graphs, with the **dimensions** of the
vertices as weights: the entries of the Perron–Frobenius vectors of the two graphs, which are `1` at
the base vertices.

See more: amp-classification-subfactors-index p.11
See more: asaeda-haagerup-exotic-subfactors p.28 -/
noncomputable def perronFourGraphs : Paragroup.FourGraphs V W :=
  P.fourGraphs
    (Sum.elim (PointedGraph.perronVector P.principal P.isConnected_principal)
      (PointedGraph.perronVector P.dualPrincipal P.isConnected_dualPrincipal)) <| by
    rintro (v | w)
    exacts [PointedGraph.perronVector_pos P.isConnected_principal v,
      PointedGraph.perronVector_pos P.isConnected_dualPrincipal w]

end Published2.PrincipalGraphPair
