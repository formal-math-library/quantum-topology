/-
The reflection of a tangle diagram with four ends in a diagonal.
-/
import Canon.Diagram.RationalTangle
import Canon.Lemmas.Diagram.TurnPlanar

/-!
# The reflection of a tangle diagram

A tangle diagram with four ends, at the corners SW, SE, NE and NW of a square, can be reflected in
the diagonal from NW to SE.  The rational tangles are those that arise from the tangle `0` by adding
integral tangles and reflecting.  If the fraction of a rational tangle is `x`, that of its
reflection is `1 / x`.

## Main definitions

* `Published2.ConwayTangle.reflect T`: the diagram `T`, reflected in the diagonal.
-/

namespace Published2.ConwayTangle

open Diagram TangleB.PD

/-- The reflection exchanges the corners NE and SW, and runs through the ends of strands at a
crossing in the opposite order. -/
private def reflectDart (n : ℕ) : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)) (Equiv.swap endNE endSW)

private theorem reflectDart_reflectDart {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    reflectDart n (reflectDart n d) = d := by
  rcases d with ⟨c, i⟩ | p <;> simp [reflectDart]

/-- A tangle diagram that is reflected is still drawn in the strip. -/
private theorem isPlanar_reflectDart (T : TangleB.PD 2 2) : TangleB.PD.IsPlanar fun d =>
    reflectDart T.numCrossings (T.edge (reflectDart T.numCrossings d)) := by
  refine (isPlanar_iff_hasFacePotentials (fun d => by simp [reflectDart_reflectDart, T.edge_edge])
    (fun d hd => T.edge_ne _ (by rw [← reflectDart_reflectDart (T.edge _), hd]))).2
    ((((isPlanar_iff_hasFacePotentials T.edge_edge T.edge_ne).1 T.planar).symm T.edge_edge).of_equiv
      (reflectDart T.numCrossings) (fun d => ?_) fun d => ?_)
  · obtain ⟨d, rfl⟩ := (rotPerm T.numCrossings 2 2).surjective d
    rw [Equiv.symm_apply_apply]
    rcases d with ⟨c, i⟩ | p
    · rw [rotPerm_apply_inl]
      change rotPerm T.numCrossings 2 2 (Sum.inl (c, -(i + 1))) = Sum.inl (c, -i)
      rw [rotPerm_apply_inl]
      exact congrArg (fun j => Sum.inl (c, j)) (by ring)
    · refine congrArg Sum.inr ?_
      revert p
      decide
  · exact congrArg (fun x => reflectDart T.numCrossings (T.edge x)) (reflectDart_reflectDart d)

/-- The **reflection** `r(T)` of a tangle diagram with four ends: the picture is reflected in the
diagonal from NW to SE.  The strand that ended at the corner NE ends at SW, the one that ended at SW
ends at NE, and the other two ends stay.  The cyclic order of the four ends at each crossing is
reversed, and the strand in front stays in front.

See more: tuzun-sikora-jones-unknot p.3 -/
def reflect (T : TangleB.PD 2 2) : TangleB.PD 2 2 where
  numCrossings := T.numCrossings
  edge d := reflectDart T.numCrossings (T.edge (reflectDart T.numCrossings d))
  edge_edge d := by simp [reflectDart_reflectDart, T.edge_edge]
  edge_ne d hd := T.edge_ne _ (by rw [← reflectDart_reflectDart (T.edge _), hd])
  oddOver := T.oddOver
  loops := T.loops
  planar := isPlanar_reflectDart T

end Published2.ConwayTangle
