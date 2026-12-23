/-
Turaev genus zero characterises alternating links: proof.
-/
import Canon.Lemmas.StandardForms.TuraevGenusZero.Alternate
import Canon.StandardForms.TuraevGenusZero.Statements

/-!
# Turaev genus zero characterises alternating links: proof
-/

namespace StandardForms.TuraevGenusZero

open Diagram

/-- The Turaev genus of every diagram is a non-negative integer, `(2 + c - s_A - s_B) / 2` for a
connected one, and a link has Turaev genus zero exactly when it is alternating; proved.

Route: the source only asserts the corollary; it is proved here on diagram codes.  An alternating
diagram reaches `s_A + s_B = c + 2 k` piece by piece, so it has genus zero
(`StandardForms.TuraevGenusZero.turaevGenus_eq_zero_of_isAlternating`).  A diagram of genus zero
splits into connected pieces of genus zero, and each is built from alternating diagrams by
connected sums (`Diagram.PD.HasMaxCircles.induction`).  In a connected sum each summand is a side
of a two-cut, and turning a side over exchanges over and under on it, so suitable turnings make
the diagram alternating (`StandardForms.TuraevGenusZero.exists_isFlipAlternating`).  Turning a
side over is a sequence of Reidemeister moves: the code is drawn with this side in a box and the
two arcs of the cut on an axis, a half turn of space about the axis that is damped outside the box
is an isotopy of the link, the turned code is the diagram of its result, and diagrams of isotopic
links are related by moves
(`StandardForms.TuraevGenusZero.IsTwoCut.reidemeisterEquivalent_flipped`). -/
theorem linkTuraevGenus_eq_zero_iff_proved :
    (∀ D : PD, 0 ≤ D.turaevGenus ∧
      (D.IsConnected →
        2 * D.turaevGenus =
          2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
            D.numCircles (fun _ : Fin D.numCrossings => true))) ∧
      ∀ D : PD, linkTuraevGenus D = 0 ↔ IsAlternatingLink D := by
  refine ⟨fun D => ⟨D.turaevGenus_nonneg, fun hc => hc.two_mul_turaevGenus⟩,
    fun D => ⟨fun h => ?_, fun ⟨E, hE, ha⟩ => ?_⟩⟩
  · rcases Nat.sInf_eq_zero.1 h with ⟨E, hE, hg⟩ | hempty
    · obtain ⟨E', hE', ha⟩ :=
        exists_alternating_of_turaevGenus_eq_zero (D := E) (by simpa using hg)
      exact ⟨E', hE.trans hE', ha⟩
    · refine absurd hempty (Set.Nonempty.ne_empty ⟨D.turaevGenus.toNat, D, ?_, ?_⟩)
      · exact PD.ReidemeisterEquivalent.refl D
      · exact (Int.toNat_of_nonneg D.turaevGenus_nonneg).symm
  · exact Nat.sInf_eq_zero.2
      (Or.inl ⟨E, hE, by simpa using turaevGenus_eq_zero_of_isAlternating ha⟩)

end StandardForms.TuraevGenusZero
