import Canon.FockGoncharov.RibbonGraph.Sanity
import Canon.Published2.TrivalentRibbonGraph.ExchangeMatrix
import Canon.Published2.TrivalentRibbonGraph.Mirror

/-!
# Tests for the mirror image of a trivalent ribbon graph

The mirror image of the mirror image is the graph. The vertices are the same, left and right turns
are exchanged, and the face paths are those of the graph, run backwards. The exchange matrix changes
its sign, so the graph of the torus with one hole is not equal to its mirror image; the two differ
by the names of the edges.
-/

namespace Published2.MirrorSanity

open FockGoncharov FockGoncharov.RibbonGraphSanity Published2.TrivalentRibbonGraph

section General

variable {E : Type*} (Γ : FockGoncharov.TrivalentRibbonGraph E)

/-- The mirror image of the mirror image is the graph. -/
theorem mirror_mirror : mirror (mirror Γ) = Γ :=
  rfl

/-- In the mirror image an end follows another one exactly when it preceded it in the graph. -/
theorem mirror_rot_eq_iff (d d' : E × Bool) : (mirror Γ).rot d = d' ↔ Γ.rot d' = d :=
  Γ.rot.symm_apply_eq.trans eq_comm

/-- The vertices of the mirror image are those of the graph. -/
theorem sameCycle_mirror_rot (d d' : E × Bool) :
    (mirror Γ).rot.SameCycle d d' ↔ Γ.rot.SameCycle d d' :=
  Equiv.Perm.sameCycle_inv

/-- Left turns in the mirror image are right turns in the graph, and conversely. -/
theorem mirror_left : (mirror Γ).left = Γ.right ∧ (mirror Γ).right = Γ.left :=
  ⟨rfl, rfl⟩

/-- An oriented edge has the same hole on its left in the mirror image as another one exactly when
the opposite oriented edges do so in the graph. -/
theorem mirror_hole_eq_iff (d d' : E × Bool) : (mirror Γ).hole d = (mirror Γ).hole d' ↔
    Γ.hole (otherEnd d) = Γ.hole (otherEnd d') := by
  have h : otherEnd⁻¹ = (otherEnd : Equiv.Perm (E × Bool)) := rfl
  rw [hole_eq_iff, hole_eq_iff, (mirror_left Γ).1, right_eq_inv_left_conj, ← Equiv.Perm.sameCycle_inv]
  conv_lhs => rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  nth_rewrite 2 [← h]
  rw [Equiv.Perm.sameCycle_conj]
  rfl

/-- The exchange matrix of the mirror image is the negative of that of the graph. -/
theorem exchangeMatrix_mirror [DecidableEq E] : exchangeMatrix (mirror Γ) = -exchangeMatrix Γ := by
  ext e f
  simp only [exchangeMatrix, mirror, Matrix.of_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib,
    neg_sub]
  rfl

end General

/-- The graph of the torus with one hole differs from its mirror image, in which the edges follow
each other in the opposite order at both vertices. -/
theorem mirror_torus_ne : mirror torus ≠ torus := fun h => by
  have h := congrArg (fun Γ => Γ.rot (0, false)) h
  revert h
  decide

/-- The mirror image of the graph of the torus with one hole becomes the graph again when the edges
`1` and `2` exchange their names. -/
theorem mirror_torus (d : Fin 3 × Bool) : (mirror torus).rot (-d.1, d.2) =
    (-(torus.rot d).1, (torus.rot d).2) := by
  revert d
  decide

end Published2.MirrorSanity
