import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# The segment as an ordered complex

The segment from `0` to `1` in `ℝ`, its vertices ordered as real numbers, and the two faces of
its edge, for the tests of the faces induced by an order.
-/

open Geometry Geometry.SimplicialComplex

noncomputable section

namespace Geometry.SimplicialComplex.FaceNotationWidening

theorem pair_indep :
    AffineIndependent ℝ ((↑) : ↥((({0, 1} : Finset ℝ)) : Set ℝ) → ℝ) :=
  (affineIndependent_of_ne ℝ (zero_ne_one (α := ℝ))).range.mono (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩)

def seg : SimplicialComplex ℝ ℝ :=
  ofAffineIndependent
    { faces := {t | t.Nonempty ∧ t ⊆ {0, 1}}
      isRelLowerSet_faces := fun _ ht =>
        ⟨ht.1, fun _ hut hu => ⟨hu, Finset.Subset.trans hut ht.2⟩⟩ }
    (pair_indep.mono (Set.iUnion₂_subset fun _ ht => Finset.coe_subset.2 ht.2))

def v0 : seg.vertices := ⟨0, Finset.singleton_nonempty _, by simp⟩

def v1 : seg.vertices := ⟨1, Finset.singleton_nonempty _, by simp⟩

def edge : seg.Simplices 1 :=
  ⟨{v0, v1}, by
    rw [show ({v0, v1} : Finset seg.vertices).map (Function.Embedding.subtype _) = {0, 1} by
      simp [v0, v1]]
    exact ⟨Finset.insert_nonempty _ _, subset_rfl⟩,
    Finset.card_pair fun h => zero_ne_one (α := ℝ) (congrArg Subtype.val h)⟩

def vert (v : seg.vertices) : seg.Simplices 0 :=
  ⟨{v}, by rw [Finset.map_singleton]; exact v.2, by simp⟩

theorem edge_enum : ⇑(edge.1.orderEmbOfFin edge.2.2) = ![v0, v1] :=
  (Finset.orderEmbOfFin_unique edge.2.2 (fun i => by fin_cases i <;> simp [edge])
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i; exact Subtype.mk_lt_mk.2 zero_lt_one)).symm

theorem orderedFace_edge :
    seg.orderedFace (Fin.succAboveOrderEmb 0) edge = vert v1 ∧
      seg.orderedFace (Fin.succAboveOrderEmb 1) edge = vert v0 :=
  ⟨Subtype.ext (by simp [orderedFace, edge_enum, vert]),
    Subtype.ext (by simp [orderedFace, edge_enum, vert])⟩

end Geometry.SimplicialComplex.FaceNotationWidening
