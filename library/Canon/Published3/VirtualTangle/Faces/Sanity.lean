/-
Tests for the faces of a virtual tangle diagram.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.BarNatan.PlanarRelabel
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Published3.VirtualTangle.Diagram.Sanity
import Canon.Published3.VirtualTangle.Faces

/-!
# Tests for the faces of a virtual tangle diagram

* Examples: the crossing has four faces, two parallel strands have three, whatever circles there
  are, and the virtual crossing and the virtual Hopf link have one.
* The faces are those of the combinatorial map whose darts are the ends of arcs.
* For a connected tangle diagram in the disk they are the regions of the disk.
* Two records of one diagram have the same number of faces.
-/

namespace Published3.VirtualTangleDiagram.Sanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ}

/-- The crossing has four faces, two parallel strands have three, whatever circles there are, and
the virtual crossing and the virtual Hopf link have one. -/
theorem numFaces_examples : numFaces (crossing true) = 4 ∧ numFaces (parallel 0) = 3 ∧
    numFaces (parallel 5) = 3 ∧ numFaces virtualCrossing = 1 ∧ numFaces virtualHopfLink = 1 := by
  decide +kernel

/-- The number of faces is that of any combinatorial map whose darts are the ends of arcs, in their
cyclic order around the crossings and around the outside of the disk, and whose edges are the
arcs. -/
theorem numFaces_eq_card {V E F : Type*} (D : VirtualTangleDiagram k)
    (M : CombinatorialMapB (ArcEnd (Fin D.numCrossings) (fun _ => 4) k) V E F)
    (hr : M.rot = ArcDiagram.rotPerm _ _ _) (hf : M.flip = D.arcs.pairPerm) :
    numFaces D = Nat.card F := by
  have h1 : M.flip⁻¹ = M.flip := by
    ext x
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (M.flip_flip x).symm
  have h2 : (M.rot * M.flip)⁻¹ = M.flip * (M.rot⁻¹ * M.flip) * M.flip⁻¹ := by
    rw [mul_inv_rev, h1, mul_assoc, mul_assoc, show M.flip * M.flip = 1 from
      Equiv.ext M.flip_flip, mul_one]
  have h3 : ∀ x y, M.face (M.flip x) = M.face (M.flip y) ↔ (M.rot * M.flip).SameCycle x y := by
    intro x y
    rw [M.face_eq_iff, ← Equiv.Perm.sameCycle_inv (f := M.rot * M.flip), h2,
      Equiv.Perm.sameCycle_conj, h1]
  have h4 := Diagram.numCycles_eq_card_range (M.rot * M.flip) (M.face ∘ M.flip)
    (fun x => (h3 _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
    fun x y h => (h3 x y).1 h
  rw [(M.face_surjective.comp M.flip.surjective).range_eq, Nat.card_univ, hr, hf] at h4
  exact h4

/-- In a tangle diagram in the disk, the faces are the regions of the disk, if the diagram is
connected and has no closed curves without crossings; each further piece adds a face, and each
closed curve takes one away. -/
theorem numFaces_ofPlanar (T : TangleDiagram k) :
    numFaces (ofPlanar T) + T.arcs.loops + 1 = T.regions + T.arcs.numPieces :=
  T.isRegions.2.2.2.2.trans (add_comm _ _)

/-- Two records of one diagram have the same number of faces. -/
theorem numFaces_eq_of_isIso {D D' : VirtualTangleDiagram k} (h : IsIso D D') :
    numFaces D = numFaces D' := by
  obtain ⟨-, e, r, hp, -⟩ := h
  refine Diagram.numCycles_eq_of_conj (relabelEquiv e r) _ _ fun x => ?_
  rw [relabelEquiv_apply, relabelEquiv_apply]
  change ArcDiagram.rotPerm _ _ _ (D'.arcs.pair (relabel e r x)) =
    relabel e r (ArcDiagram.rotPerm _ _ _ (D.arcs.pair x))
  rw [hp]
  rcases D.arcs.pair x with q | ⟨c, p⟩
  · rfl
  · have key : ∀ p i : Fin 4, finRotate 4 (p + i) = finRotate 4 p + i := by decide
    exact congrArg (fun j => (Sum.inr ⟨e c, j⟩ : ArcEnd (Fin D'.numCrossings) (fun _ => 4) k))
      (key p (r c))

end Published3.VirtualTangleDiagram.Sanity
