import Canon.Published2.OrderComplex
import Canon.Topology.PiecewiseLinear.SimplicialManifold

/-!
# The order complex as an ordered complex

* `Published2.OrderComplex.orderedComplex`: the order complex of a partially ordered set, with the
  vertices of its simplices in order.
-/

namespace Published2.OrderComplex

/-- The order complex of a partially ordered set `P` as an ordered complex: the vertices of a
simplex, which is a chain, have the order that they have in `P`.

See more: brady-mccammond-braids-posets-orthoschemes p.3 -/
def orderedComplex (P : Type*) [PartialOrder P] : OrderedSimplicialComplex P where
  toPreAbstractSimplicialComplex := (orderComplex P).toPreAbstractSimplicialComplex
  lt := (· < ·)
  exists_mem_of_lt {v w} h := by
    classical
    exact ⟨{v, w}, ⟨Finset.insert_nonempty v {w}, by simpa using IsChain.pair h.le⟩,
      by simp, by simp⟩
  irrefl := lt_irrefl
  trans _ _ _ _ _ _ _ _ := lt_trans
  total _ hs v hv w hw hvw := (hs.2 hv hw hvw).imp (·.lt_of_ne hvw) (·.lt_of_ne hvw.symm)

end Published2.OrderComplex
