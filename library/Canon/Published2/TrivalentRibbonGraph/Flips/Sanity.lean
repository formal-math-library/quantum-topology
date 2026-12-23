/-
Tests for sequences of flips and for the holes across a flip.
-/
import Canon.FockGoncharov.Atlas
import Canon.FockGoncharov.Flip.Sanity
import Canon.Published2.TrivalentRibbonGraph.Flips

/-!
# Tests for `Published2.TrivalentRibbonGraph.flips` and `flipHole`

* The charts of the two atlases after a sequence of flips are the charts of the graph that has been
  reached.
* The relations between flips: the square, the commuting flips and the pentagon.
* The order of the flips matters.
* The correspondence of the holes is the only one that keeps the holes on the left of the unchanged
  oriented edges.  The new edge separates the two holes at which the old edge ends.
-/

namespace Published2.TrivalentRibbonGraph.Sanity

open FockGoncharov FockGoncharov.RibbonGraphSanity

section General

variable {E : Type} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The coordinates on the `X`-space in the chart after a sequence of flips are those of a chart of
the graph that has been reached. -/
theorem xChart_append {K : Type*} [Field K] (x : E → K) (u v : List E) :
    xChart Γ x (u ++ v) = xChart (flips Γ u) (xChart Γ x u) v := by
  induction u generalizing Γ x with
  | nil => rfl
  | cons k u ih => exact ih (Γ.flip k) (xFlip Γ k x)

/-- The coordinates on the `A`-space in the chart after a sequence of flips are those of a chart of
the graph that has been reached. -/
theorem aChart_append {K : Type*} [Field K] (a : E → K) (u v : List E) :
    aChart Γ a (u ++ v) = aChart (flips Γ u) (aChart Γ a u) v := by
  induction u generalizing Γ a with
  | nil => rfl
  | cons k u ih => exact ih (Γ.flip k) (aFlip Γ k a)

/-- Two flips at the same edge give the graph back, with the two ends of the edge exchanged. -/
theorem flips_square {k : E} (h : ¬Γ.IsLoop k) :
    flips Γ [k, k] = Γ.conj (Equiv.swap (k, false) (k, true)) :=
  FlipSanity.flip_flip Γ k h

/-- An edge that has become a loop is not flipped. -/
theorem flips_of_isLoop {k l : E} (h : (Γ.flip k).IsLoop l) : flips Γ [k, l] = Γ.flip k :=
  FlipSanity.flip_of_isLoop _ _ h

/-- Flips at edges without a common vertex commute. -/
theorem flips_comm {k l : E} (h : ∀ a b : Bool, ¬Γ.rot.SameCycle (k, a) (l, b)) :
    flips Γ [k, l] = flips Γ [l, k] :=
  FlipSanity.flip_comm Γ k l h

/-- The hole on the left of an oriented edge that is not flipped stays on its left. -/
theorem flipHole_hole {k : E} {d : E × Bool} (hd : d.1 ≠ k) :
    flipHole Γ k (Γ.hole d) = (Γ.flip k).hole d :=
  congrArg (Γ.flip k).hole (if_neg hd)

/-- This property determines the correspondence of the holes. -/
theorem eq_flipHole {k : E} (h : ¬Γ.IsLoop k) (f : Γ.Hole → (Γ.flip k).Hole)
    (hf : ∀ d : E × Bool, d.1 ≠ k → f (Γ.hole d) = (Γ.flip k).hole d) : f = flipHole Γ k := by
  funext p
  obtain ⟨d, hd, rfl⟩ := FlipSanity.exists_hole_eq Γ k h p
  rw [hf d hd, flipHole_hole Γ hd]

/-- The new edge has on its two sides the holes at which the old edge ends. -/
theorem hole_flip_edge {k : E} (h : ¬Γ.IsLoop k) (b : Bool) :
    (Γ.flip k).hole (k, b) = flipHole Γ k (Γ.hole (Γ.rot (k, b))) := by
  rw [flipHole_hole Γ (rot_ne_edge Γ h b), ← hole_left (Γ.flip k) (k, b),
    left_eq (Γ.flip k) (rot_flip Γ h b).2.2]

end General

/-- **The pentagon.** Five alternating flips at two edges with one common vertex give the graph
back, with the two edges exchanged. -/
theorem flips_pentagon :
    flips tetrahedron [0, 1, 0, 1, 0] = tetrahedron.conj FlipSanity.pentagonRelabel := by
  simp only [flips, List.foldl_cons, List.foldl_nil]
  exact FlipSanity.tetrahedron_pentagon.2

/-- In the theta graph in the plane the first flip makes the other two edges loops, and so the
second flip does nothing. -/
theorem flips_pants : flips pants [0, 1] = pants.flip 0 ∧ flips pants [1, 0] = pants.flip 1 :=
  ⟨flips_of_isLoop _ FlipSanity.pants_flip_isLoop.2.1, flips_of_isLoop _ (by decide)⟩

/-- The flip of the dumbbell graph at its bridge gives a theta graph.  The new edge separates the
two holes inside the loops, while the outer hole was on both sides of the bridge. -/
theorem flipHole_dumbbell :
    dumbbell.hole (1, false) = dumbbell.hole (1, true) ∧
      flipHole dumbbell 1 (dumbbell.hole (0, false)) = (dumbbell.flip 1).hole (1, false) ∧
      flipHole dumbbell 1 (dumbbell.hole (2, false)) = (dumbbell.flip 1).hole (1, true) := by
  decide

end Published2.TrivalentRibbonGraph.Sanity
