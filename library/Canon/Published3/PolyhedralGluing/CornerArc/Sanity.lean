/-
Tests for the normal arcs in the faces of a gluing of polyhedra.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.CornerArc
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Published3.PolyhedralGluing.CornerArc

/-!
# Tests

* Each corner is cut off by the given number of arcs.
* The arcs have two ends each and do not meet.
* With one arc at each corner they are the arcs of the links of the vertices.
-/

namespace Published3.PolyhedralGluing.CornerArcSanity

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) (w : D → ℕ)

/-- The **number of arcs** that cut off the corner between two sides of a face with more than two
sides. -/
theorem card_corner {d : D} (hd : G.next (G.next d) ≠ d) :
    Nat.card {p : Crossing (G.sideCount w) // p.1 = G.next d ∧ (G.cornerArc w p).1 = d} =
      w (G.next d) := by
  have h0 (i : Fin (w (G.next d))) : i.1 < w (G.next d) + w (G.next (G.next d)) := by omega
  let f (i : Fin (w (G.next d))) :
      {p : Crossing (G.sideCount w) // p.1 = G.next d ∧ (G.cornerArc w p).1 = d} :=
    ⟨⟨G.next d, i.1, h0 i⟩, rfl, by
      rw [(G.cornerArc_of_lt (p := ⟨G.next d, i.1, h0 i⟩) i.2).1, Equiv.symm_apply_apply]⟩
  refine (Nat.card_eq_of_bijective f ⟨fun i j h => ?_, fun p => ?_⟩).symm.trans
    (Nat.card_fin _)
  · exact Fin.ext (congrArg (fun p => p.1.2.1) h :)
  · obtain ⟨p, h1, h2⟩ := p
    have h3 : p.2.1 < w p.1 := by
      by_contra h3
      refine hd ?_
      rw [← h1, ← (G.cornerArc_of_le (not_lt.1 h3)).1, h2]
    exact ⟨⟨p.2.1, by rwa [← h1]⟩, Subtype.ext (Crossing.ext_val h1.symm rfl)⟩

/-- An arc has two ends. -/
theorem cornerArc_cornerArc (p : Crossing (G.sideCount w)) : G.cornerArc w p ≠ p ∧
    G.cornerArc w (G.cornerArc w p) = p :=
  ⟨G.cornerArc_ne p, G.cornerArc_involutive p⟩

/-- The arcs **do not meet**: the ends of an arc are on the same side of any other one. -/
theorem passes_iff (p q : Crossing (G.sideCount w)) :
    G.Passes _ p.place (G.cornerArc w p).place q.place ↔
      G.Passes _ p.place (G.cornerArc w p).place (G.cornerArc w q).place := by
  refine ⟨G.passes_cornerArc p q, fun h => ?_⟩
  have h1 := G.passes_cornerArc p _ h
  rwa [G.cornerArc_involutive q] at h1

/-- One arc at each corner: the arcs of the **links of the vertices**. -/
theorem cornerArc_one (p : Crossing (G.sideCount 1)) : G.cornerArc 1 p = G.vertexLink.arc p := by
  obtain ⟨d, i, hi⟩ := p
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    have : i < 2 := hi
    omega
  · exact Crossing.ext_val rfl rfl
  · exact Crossing.ext_val rfl rfl

end Published3.PolyhedralGluing.CornerArcSanity
