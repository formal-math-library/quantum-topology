import Canon.Lemmas.Links2.Paragroup.ConnectionWeights
import Canon.Published2.Paragroup.BiunitaryConnection
import Canon.Published2.Paragroup.FourGraphs.Sanity

/-!
# Tests of biunitary connections between two graphs

The Dynkin diagram `A₃` has a connection to itself, with its two sides exchanged. Two graphs with a
biunitary connection have the same Perron–Frobenius eigenvalue, and every vertex has a vertical
edge.
-/

namespace Published2.Paragroup.BiunitaryConnection.Sanity

open FourGraphs.Sanity

/-! ### The Dynkin diagram `A₃` -/

/-- The Dynkin diagram `A₃` with its weights; its middle vertex lies on the given side. -/
noncomputable def graphThree (s : Bool) : WeightedGraph (Fin 3) :=
  (StringGraph.ofPerronFrobenius (pathThree s) (isPerronFrobenius_pathThree s) 0).toWeightedGraph

/-- The connection of the subfactor of index two. -/
noncomputable def three : BiunitaryConnection (graphThree true) (graphThree false) where
  Edge a c := Fin (if (a = 1) ≠ (c = 1) then 1 else 0)
  side_eq := squareThree.side_eq
  value := connectionThree
  isBiunitary := isBiunitary_connectionThree
  dim := √2
  dim_pos := by positivity
  sum_lower := isPerronFrobenius_squareThree.sum_lowerWeight
  sum_upper := isPerronFrobenius_squareThree.sum_upperWeight

/-! ### Properties -/

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : WeightedGraph V} {L : WeightedGraph W}

/-- Every graph has a biunitary connection to itself whose vertical edges have the eigenvalue
one. -/
theorem exists_dim_eq_one (K : WeightedGraph V) : ∃ α : BiunitaryConnection K K, α.dim = 1 :=
  ⟨one K, rfl⟩

/-- Two graphs with a biunitary connection have the same Perron–Frobenius eigenvalue. -/
theorem eigenvalue_eq (α : BiunitaryConnection K L) [Nonempty V] : L.eigenvalue = K.eigenvalue :=
  α.eigenvalue_eq

/-- Every vertex of the upper graph has a vertical edge. -/
theorem exists_edge (α : BiunitaryConnection K L) (v : V) : ∃ w, Nonempty (α.Edge v w) :=
  α.exists_edge v

/-- Every vertex of the lower graph has a vertical edge. -/
theorem exists_edge_lower (α : BiunitaryConnection K L) (w : W) : ∃ v, Nonempty (α.Edge v w) :=
  α.conjugate.exists_edge w

/-- The eigenvalue of the vertical edges is at least one. -/
theorem one_le_dim (α : BiunitaryConnection K L) [Nonempty V] : 1 ≤ α.dim :=
  α.one_le_dim

/-- The four graphs of a connection satisfy the Perron–Frobenius condition. -/
theorem isPerronFrobenius (α : BiunitaryConnection K L) [Nonempty V] :
    (fourGraphs K L α.Edge α.side_eq).IsPerronFrobenius K.eigenvalue α.dim where
  upper := ⟨K.eigenvalue_pos, K.weight_pos, K.sum_adj⟩
  lower := ⟨K.eigenvalue_pos, L.weight_pos, α.eigenvalue_eq ▸ L.sum_adj⟩
  sum_lowerWeight := α.sum_lower
  sum_upperWeight := α.sum_upper

end Published2.Paragroup.BiunitaryConnection.Sanity
