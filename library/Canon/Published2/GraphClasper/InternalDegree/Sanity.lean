import Canon.Clasper.AEquivalence
import Canon.Clasper.Graph.Sanity
import Canon.Clasper.GraphDegree
import Canon.Published2.GraphClasper.InternalDegree

/-!
# Tests for the internal degree of a graph clasper

The standard Y-shaped clasper has internal degree one, a band with two disk-leaves has internal
degree zero; the `A`-degree of a connected clasper is its internal degree, if there are no
disk-leaves; and the other numbers of a tree clasper are determined by the internal degree.
-/

namespace Published2.GraphClasper.InternalDegreeSanity

open scoped Manifold ContDiff
open _root_.Clasper

/-- Example. The flat clasper with one node, joined to three leaves. -/
theorem internalDegree_flatY (γ : Set (ℝ × ℂ)) (hl) (hn) : internalDegree (flatY γ hl hn) = 1 :=
  rfl

/-- Example. Two disk-leaves joined by a band. -/
theorem internalDegree_stdTree : internalDegree stdTree = 0 := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The `A`-degree of a connected clasper without disk-leaves is its internal degree. -/
theorem bidegree_fst (G : _root_.Clasper.GraphClasper o γ) (hG : IsConnected G.carrier)
    (hd : G.numDiskLeaves = 0) : (G.bidegree hG).1 = internalDegree G := by
  simp [_root_.Clasper.GraphClasper.bidegree, internalDegree, hd]

/-- The `A`-degree, the least number of disk-leaves and nodes of a component, is the internal degree
when the clasper is connected and has no disk-leaves. -/
theorem aDegree_eq (G : _root_.Clasper.GraphClasper o γ) (hG : IsConnected G.carrier)
    (hd : G.numDiskLeaves = 0) : G.aDegree = internalDegree G := by
  have key : ∀ x ∈ G.carrier, componentADegree G.carrier G.diskLeaf G.node x = G.numNodes := by
    intro x hx
    have h0 : IsEmpty (Fin G.numDiskLeaves) := by
      rw [hd]
      infer_instance
    have h1 : {v : Fin G.numNodes | G.node v ⊆ G.carrier} = Set.univ :=
      Set.eq_univ_of_forall fun v => G.node_subset_carrier v
    rw [componentADegree, hG.isPreconnected.connectedComponentIn hx, h1, Set.ncard_univ,
      Nat.card_fin, Set.eq_empty_of_isEmpty {d | G.diskLeaf d ⊆ G.carrier}, Set.ncard_empty,
      Nat.zero_add]
  rw [_root_.Clasper.GraphClasper.aDegree, minComponentADegree, Set.image_congr key,
    hG.nonempty.image_const, csInf_singleton, internalDegree]

/-- The ends of the edges: three at each node, and one at each other constituent. -/
theorem two_mul_numEdges (G : _root_.Clasper.GraphClasper o γ) :
    2 * G.numEdges = G.numLeaves + G.numDiskLeaves + 3 * internalDegree G :=
  G.two_mul_numEdges

/-- A tree clasper of internal degree `n` has `n + 2` leaves and disk-leaves. -/
theorem numLeaves_add_numDiskLeaves [T2Space M] {G : _root_.Clasper.GraphClasper o γ}
    (hG : G.IsTree) : G.numLeaves + G.numDiskLeaves = internalDegree G + 2 :=
  hG.counts.2

end Published2.GraphClasper.InternalDegreeSanity
