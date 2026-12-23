/-
A component of a link together with a parallel of a component.
-/
import Canon.Knot.Tube
import Canon.Published3.Knot.LinkUnion

/-!
# A component of a link and a parallel

The linking matrix of a framed link has as its entries the linking numbers of the components with
the parallels along which the framings push the components.

## Main definitions

* `Published3.componentAndParallel T i j`: the link formed by the `i`-th component of a link and
  the parallel of its `j`-th component with respect to the tube `T`.
-/

open scoped Manifold

noncomputable section

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- A component of a link has no point in common with a parallel of a component. -/
theorem disjoint_carrier_parallel (T : Knot.Tube L) (i j : Fin n) :
    Disjoint (L.component i).carrier (T.parallel j).carrier := by
  simp only [Set.disjoint_left, Knot.Link.carrier, Set.mem_iUnion]
  rintro _ ⟨_, s, rfl⟩ ⟨_, t, h⟩
  exact one_ne_zero (T.injective (h.trans (T.core i s).symm)).2.1

/-- The link `Lᵢ ∪ Lⱼ'` with two components: the `i`-th component of the link `L`, and the parallel
`Lⱼ'` of its `j`-th component, pushed off along the framing that the tube `T` of `L` gives.  The two
indices may be equal.  In the 3-sphere the linking numbers of these pairs are the entries of the
linking matrix of `L` with its framing.

See more: beke-hayden-tour-dimension-four p.7
Convention: the framing is given by a tube `T` of the link, the parallel being `t ↦ T j (t, 1)`. -/
def componentAndParallel (T : Knot.Tube L) (i j : Fin n) : Knot.Link (𝓡 3) M 2 :=
  linkUnion (L.component i) (T.parallel j) (disjoint_carrier_parallel T i j)

end Published3
