/-
Tests for the ends of the edges of a triangulation.
-/
import Canon.Published3.ThreeDIndex.EdgeEnds
import Canon.ThreeDIndex.Index

/-!
# Tests for `Published3.edgeEnds`

* The ends of the edge that joins two vertices of a tetrahedron.
* The incidence matrix of vertices and edges counts the ends.
* Example: the three-sphere as one tetrahedron with its sides folded together in pairs.  It has two
  vertices, a loop at each of them and an edge which joins them.
-/

namespace Published3.EdgeEndsSanity

open TuraevViro

variable {M : Type*} [TopologicalSpace M]

/-- The edge which joins the vertices `a` and `b` of a tetrahedron has its ends at the vertices of
the triangulation that `a` and `b` represent. -/
theorem edgeEnds_edge (T : GluedTetrahedra M) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    edgeEnds T (T.edge t ⟨{a, b}, Finset.card_pair h⟩) = s(T.cuspAt t a, T.cuspAt t b) := by
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  change Multiset.map _ (insert a {b} : Finset (Fin 4)).val = _
  rw [Finset.insert_val_of_notMem (by simpa using h)]
  rfl

open Classical in
/-- The entry of the incidence matrix at a vertex and an edge is the number of the ends of the edge
at the vertex. -/
theorem cuspIncidence_eq_count (T : GluedTetrahedra M) (h : T.Cusp) (e : T.Edge) :
    T.cuspIncidence h e = (edgeEnds T e).toMultiset.count h := by
  have key (m : {m : Multiset T.Cusp // m.card = 2}) :
      ((Sym2.equivMultiset T.Cusp).symm m).toMultiset = m.1 := by
    obtain ⟨z, rfl⟩ := (Sym2.equivMultiset T.Cusp).surjective m
    rw [Equiv.symm_apply_apply]
    induction z
    rfl
  induction e using Quot.ind with | mk x => ?_
  refine Eq.trans ?_ (congrArg (Multiset.count h) (key _)).symm
  rw [Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun a _ => eq_comm)

/-- The two pairs of sides of a tetrahedron: those opposite to `0` and `1`, and those opposite to
`2` and `3`. -/
def sides : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), ![![0, 1], ![2, 3]] p.1 (if p.2 then 1 else 0))
  invFun x := ![(0, false), (0, true), (1, false), (1, true)] x.2
  left_inv := by decide
  right_inv := by decide

/-- One tetrahedron, folded together along the edges `{2, 3}` and `{0, 1}`: each side is glued to
the other one of its pair by the exchange of the two opposite vertices. -/
def folded : GluedTetrahedra
    (GluedSpace sides ![Equiv.swap 0 1, Equiv.swap 2 3] fun _ _ => False) where
  Tet := Unit
  Face := Fin 2
  side := sides
  perm := ![Equiv.swap 0 1, Equiv.swap 2 3]
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Example: the folded tetrahedron has two vertices.  The edge `{0, 1}` is a loop at one of them,
`{2, 3}` is a loop at the other one, and `{0, 2}` joins the two. -/
theorem edgeEnds_folded :
    ∃ A B : folded.Cusp, A ≠ B ∧ edgeEnds folded (folded.edge () ⟨{0, 1}, rfl⟩) = s(A, A) ∧
      edgeEnds folded (folded.edge () ⟨{2, 3}, rfl⟩) = s(B, B) ∧
      edgeEnds folded (folded.edge () ⟨{0, 2}, rfl⟩) = s(A, B) := by
  have h01 : folded.cuspAt () 1 = folded.cuspAt () 0 :=
    Quot.sound ⟨(0 : Fin 2), rfl, by decide, rfl⟩
  have h23 : folded.cuspAt () 3 = folded.cuspAt () 2 :=
    Quot.sound ⟨(1 : Fin 2), rfl, by decide, rfl⟩
  refine ⟨folded.cuspAt () 0, folded.cuspAt () 2, fun h => ?_, ?_, ?_, ?_⟩
  · have hp : ∀ (f : Fin 2) (a : Fin 4), decide (a < 2) =
        decide ((![Equiv.swap 0 1, Equiv.swap 2 3] : Fin 2 → Equiv.Perm (Fin 4)) f a < 2) := by
      decide
    exact Bool.noConfusion ((congrArg (Quot.lift (fun x : Unit × Fin 4 => decide (x.2 < 2))
      fun x y ⟨f, _, _, hy⟩ => hy ▸ hp f x.2) h : true = false))
  · exact (edgeEnds_edge folded () (by decide)).trans (by rw [h01])
  · exact (edgeEnds_edge folded () (by decide)).trans (by rw [h23])
  · exact edgeEnds_edge folded () (by decide)

end Published3.EdgeEndsSanity
