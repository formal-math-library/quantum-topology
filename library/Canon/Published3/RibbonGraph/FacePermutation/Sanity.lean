/-
Tests for the face permutation of a ribbon graph.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.GaussDiagram.SmallDiagrams
import Canon.GaussDiagram.RibbonGraph
import Canon.Published3.RibbonGraph.FacePermutation

/-!
# Tests for the face permutation of a ribbon graph
-/

namespace Published3.RibbonGraph

open Combinatorics GaussDiagramB.SmallDiagrams

/-- The cycles of the face permutation and the vertices without half-edges are the boundary circles
of the surface of the ribbon graph. -/
theorem card_cycles_facePerm {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G))) + (Set.range G.vert)ᶜ.ncard =
      G.numBoundary Set.univ := by
  have h : G.flipOn Set.univ = Function.Involutive.toPerm G.flip G.flip_flip :=
    Equiv.ext fun x => if_pos (Set.mem_univ _)
  have h' : Equiv.Perm.SameCycle.setoid (facePerm G) =
      Equiv.Perm.SameCycle.setoid (G.next * G.flipOn Set.univ) :=
    Setoid.ext fun _ _ => by
      rw [h]
      exact Equiv.Perm.sameCycle_inv
  rw [RibbonGraph.numBoundary, h']

/-- In a cell decomposition of a closed oriented surface the face on the right of a half-edge, which
is on the left of the other end of its edge, corresponds to the cycle of the half-edge. -/
theorem sameCycle_facePerm_iff {D V E F : Type*} [Finite D] [Finite V]
    (M : CombinatorialMapB D V E F) (G : RibbonGraph V D) (h1 : G.flip = M.flip)
    (h2 : G.next = M.rot) (d d' : D) :
    (facePerm G).SameCycle d d' ↔ M.face (M.flip d) = M.face (M.flip d') := by
  have hf : M.flip⁻¹ = M.flip := Equiv.ext fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (M.flip_flip x).symm
  have h3 : facePerm G = M.flip * (M.rot⁻¹ * M.flip) * M.flip⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel_right, ← h2, facePerm, mul_inv_rev]
    exact congrArg (· * _) (Equiv.ext (congrFun h1))
  rw [M.face_eq_iff, h3, Equiv.Perm.sameCycle_conj, hf]

/-- Two loops at one vertex whose half-edges follow each other in the order of the list. -/
def twoLoops (σ : Equiv.Perm (Fin 4)) (h : ∀ x y, ∃ n : Fin 4, (σ ^ (n : ℕ)) x = y) :
    RibbonGraph Unit (Fin 4) where
  vert _ := ()
  flip x := Equiv.swap 0 1 (Equiv.swap 2 3 x)
  flip_flip := by decide
  flip_ne := by decide
  next := σ
  vert_next _ := rfl
  exists_pow_next_eq x y _ := (h x y).imp' _ fun _ => id

/-- Two loops side by side have three faces in the plane, the inner sides of the loops and the outer
face, while two loops that cross have a single face, on the torus. -/
theorem facePerm_twoLoops :
    (facePerm (twoLoops (List.formPerm [0, 1, 2, 3]) (by decide)) = Equiv.swap 0 2) ∧
      facePerm (twoLoops (List.formPerm [0, 2, 1, 3]) (by decide)) =
        List.formPerm [0, 2, 1, 3] := by
  decide

/-- The diagram of the trefoil has five faces, as a diagram in the plane with three crossings
should; that of the virtual trefoil has two, and its surface is a torus. -/
theorem numCycles_facePerm_trefoil :
    Diagram.numCycles (facePerm trefoil.ribbonGraph) = 5 ∧
      Diagram.numCycles (facePerm virtualTrefoil.ribbonGraph) = 2 := by
  decide

end Published3.RibbonGraph
