import Canon.ThreeDIndex.CuspTriangulation

/-!
# The corner weights of cycles on the cusps of an ideal triangulation

A normal curve on the cusp tori of an ideal triangulation crosses the truncation triangles in arcs
that cut off one corner each. The signed numbers of the arcs at the corners determine its homology
class.

## Main definition

* `Published2.CuspWeights.closedWeights T`: the weights at the corners that make up cycles.
-/

open TuraevViro

namespace Published2.CuspWeights

/-- The **corner weights of the 1-cycles** on the cusps of an ideal triangulation: integers
`w (t, a, c)` at the corners of the truncation triangles, each the signed number of arcs that cut
off the corner, such that on the two sides of every face as many arcs leave one triangle as enter
the other.

See more: ghrs-1-efficient-triangulations p.18
Convention: an arc counts `+1` if it turns anticlockwise around the corner as seen from the cusp; the unused entries, those `w (t, a, a)` and those at vertices that are not ideal, are zero. -/
def closedWeights {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) :
    AddSubgroup (T.Tet → Fin 4 → Fin 4 → ℤ) where
  carrier := {w | (∀ t a, w t a a = 0) ∧ (∀ t a c, ¬T.ideal t a → w t a c = 0) ∧
    T.sideFlux w ∈ T.peripheralCycles}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, by
    convert T.peripheralCycles.zero_mem using 1
    ext
    simp [GluedTetrahedra.sideFlux]⟩
  add_mem' := fun {v w} hv hw => ⟨fun t a => by simp [hv.1, hw.1], fun t a c h => by
    simp [hv.2.1 t a c h, hw.2.1 t a c h], by
    convert T.peripheralCycles.add_mem hv.2.2 hw.2.2 using 1
    ext
    simp only [GluedTetrahedra.sideFlux, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩
  neg_mem' := fun {w} hw => ⟨fun t a => by simp [hw.1], fun t a c h => by simp [hw.2.1 t a c h], by
    convert T.peripheralCycles.neg_mem hw.2.2 using 1
    ext
    simp only [GluedTetrahedra.sideFlux, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩

end Published2.CuspWeights
