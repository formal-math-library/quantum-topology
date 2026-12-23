import Canon.Jacobi.BoundaryConnectedProjection.Sanity
import Canon.Jacobi.Product
import Canon.Published2.JacobiDiagram.DiagramClass

/-!
# Tests for the class of a Jacobi diagram

* A diagram without closed components has its own class; on a skeleton without free legs the notion
  is the boundary-connected projection of the library.
* The class changes its sign with the cyclic order at a vertex.
* The theta graph has class zero, alone and beside a chord; the chord alone does not.
-/

namespace Published2.JacobiDiagram.DiagramClassSanity

open Jacobi SupportSpace ListedDiagram BoundaryConnectedProjectionSanity

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- Property. A diagram in which every component has a univalent vertex has its own class. -/
theorem diagramClass_toSupport (D : TangleDiagram S) :
    diagramClass k κ D.toSupport = TangleSpace.of k κ D :=
  dif_pos D.linked_leg

/-- Property. A diagram with a vertex that no chain of edges joins to a univalent vertex has class
zero. -/
theorem diagramClass_eq_zero {D : ListedDiagram S} (v : D.V)
    (hv : ∀ l : D.L, ¬ D.graph.Linked (Sum.inl v) (Sum.inr l)) : diagramClass k κ D = 0 :=
  dif_neg fun h => (h v).elim hv

/-- Property. Reversing the cyclic order at a trivalent vertex changes the sign of the class, closed
components or not. -/
theorem diagramClass_swapSlots (D : ListedDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    diagramClass k κ (D.swapSlots v i j) = -diagramClass k κ D := by
  by_cases h : HasNoClosedComponent D.graph
  · have h1 : HasNoClosedComponent (D.swapSlots v i j).graph :=
      (forall_exists_linked_swapSlots_iff D v i j).2 h
    rw [diagramClass, dif_pos h1, diagramClass, dif_pos h, ← TangleSpace.of_swapSlots (i := i)
      (j := j) _ (show D.V from v) hij]
    rfl
  · have h1 : ¬ HasNoClosedComponent (D.swapSlots v i j).graph := fun h1 =>
      h ((forall_exists_linked_swapSlots_iff D v i j).1 h1)
    rw [diagramClass, dif_neg h1, diagramClass, dif_neg h, neg_zero]

/-- Link. On a skeleton without free legs the class of a diagram is its image under the
boundary-connected projection. -/
theorem ofTangle_diagramClass {X : Type} (closed : X → Bool) (D : ListedDiagram X) :
    ofTangle (diagramClass k (skeletonKinds closed) D) =
      (boundaryConnectedProjection k closed (of k closed D) : SupportSpace k closed) := by
  classical
  rw [boundaryConnectedProjection_of]
  by_cases h : D.IsBoundaryConnected
  · rw [if_pos h]
    exact (congrArg ofTangle (dif_pos h)).trans (ofTangle_of _)
  · rw [if_neg h]
    exact (congrArg ofTangle (dif_neg h)).trans (map_zero _)

/-- Value. A chord with both ends on one component of a skeleton does not have class zero. -/
theorem diagramClass_chord (closed : Bool → Bool) (b : Bool) :
    diagramClass ℚ (skeletonKinds closed) (chordOn b) ≠ 0 := fun h => by
  have h1 := ofTangle_diagramClass ℚ closed (chordOn b)
  rw [h, map_zero, (boundaryConnectedProjection_of_chordOn closed b).1] at h1
  exact (boundaryConnectedProjection_of_chordOn closed b).2 h1.symm

/-- Value. A chord on a circle together with a theta graph has class zero. -/
theorem diagramClass_chordTheta (κ : Unit → SiteKind) : diagramClass ℚ κ chordTheta = 0 := by
  refine diagramClass_eq_zero ℚ κ (D := chordTheta) (Sum.inl 0) fun l hl => ?_
  obtain ⟨b', hb', -⟩ := Diagram.Linked.of_sum_inl
    (G := Diagram.theta) (K := SmallDiagram.strut.graph) (a := Sum.inl 0) hl
  rcases l with l | l
  · exact l.elim
  · rcases b' with v | e
    · simp at hb'
    · exact e.elim

/-- Value. The theta graph, a closed component, has class zero. -/
theorem diagramClass_theta : diagramClass ℚ κ (.ofClosed S Diagram.theta) = 0 :=
  diagramClass_eq_zero ℚ κ (D := .ofClosed S Diagram.theta) (0 : Fin 2) fun l => Empty.elim l

end Published2.JacobiDiagram.DiagramClassSanity
