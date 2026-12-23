import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Lemmas.Links2.GraphHomology.Map
import Canon.Published2.GraphHomology.Map

/-!
# Tests of the maps on the homology of graphs that maps of graphs induce

The example is the self-map of the rose with two petals `a = (false, true)` and `b = (true, true)`
that takes `a` to `b a b⁻¹ a` and `b` to `a`.
-/

namespace Published2.GraphHomology.MapSanity

variable {V L W K : Type*} {R : Type*} [CommRing R] {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- The chain of `a` goes to twice itself. -/
theorem chainMap_exampleMap :
    (chainMap ℚ GraphMap.exampleMap (pathChain ℚ (Graph.rose Bool) [(false, true)])).1 (false, true) =
      2 := by
  rw [chainMap_pathChain, pathChain_apply]
  simp [GraphMap.exampleMap, GraphMap.mapPath, Graph.rose]

/-- The cycle `b` goes to `a`. -/
theorem cycleMap_exampleMap (h : (pathChain ℚ (Graph.rose Bool) [(true, true)]).1 ∈
    cycles ℚ (Graph.rose Bool)) :
    (cycleMap ℚ GraphMap.exampleMap ⟨_, h⟩).1 (false, true) = 1 := by
  change (chainMap ℚ GraphMap.exampleMap (pathChain ℚ (Graph.rose Bool) [(true, true)])).1 _ = 1
  rw [chainMap_pathChain, pathChain_apply]
  simp [GraphMap.exampleMap, GraphMap.mapPath, Graph.rose]

/-- The example fixes the vertex and has the trace two on chains. -/
theorem lefschetzNumber_exampleMap : lefschetzNumber ℚ GraphMap.exampleMap = -1 := by
  rw [lefschetzNumber, trace_chains_rose, Fintype.sum_bool, chainMap_exampleMap, chainMap_pathChain,
    pathChain_apply]
  simp [GraphMap.exampleMap, GraphMap.mapPath, Graph.rose]
  norm_num

/-- The Lefschetz number of the identity is the Euler characteristic, here of a rose. -/
theorem lefschetzNumber_id {ι : Type*} [Fintype ι] :
    lefschetzNumber R (GraphMap.id (Graph.rose ι)) = 1 - Fintype.card ι := by
  classical
  rw [lefschetzNumber, trace_chains_rose, Finset.sum_congr rfl fun i _ => show _ = (1 : R) by
    rw [chainMap_id, LinearMap.id_apply, pathChain_apply]; simp [Graph.rose]]
  simp [GraphMap.id]

/-- A cycle has a cycle as its image, and the image of a closed path is the closed path that is the
image of the path. -/
theorem cycleMap_pathChain (f : GraphMap Γ Δ) {p : List L} (h : (pathChain R Γ p).1 ∈ cycles R Γ) :
    (cycleMap R f ⟨_, h⟩).1 = (pathChain R Δ (f.mapPath p)).1 :=
  congrArg Subtype.val (chainMap_pathChain f p)

end Published2.GraphHomology.MapSanity
