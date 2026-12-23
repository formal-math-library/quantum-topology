import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# States forced by the negative signs of a tangle

In every piece of a cut surface choose one end of each arc. The arcs on which the chosen end is
negative and the other one positive are called bad. A compatible state without bad arcs is negative
on every end that is reached from a negative end of the tangle by gluing and by crossing arcs from
the chosen end.

## Main definitions

* `Canon.SurfaceGluing.IsForcedMinus`: the ends forced to be negative.
* `Canon.SurfaceGluing.HasNoBadArc`: a state has no bad arc.
-/

noncomputable section

namespace Canon

section Count

variable {P K : Type*} [Fintype P] [DecidableEq K]

/-- A state that is negative wherever another one is has smaller sums of signs. -/
theorem signSum_le_signSum (onEdge : P → K) {s t : P → ℤˣ} (h : ∀ p, t p = -1 → s p = -1)
    (e : K) : signSum onEdge s e ≤ signSum onEdge t e := by
  refine Finset.sum_le_sum fun p _ => ?_
  rcases Int.units_eq_one_or (t p) with ht | ht
  · rcases Int.units_eq_one_or (s p) with hs | hs <;> simp [ht, hs]
  · simp [ht, h p ht]

/-- Two states with equal sums of signs, one negative wherever the other is, are equal. -/
theorem eq_of_signSum_eq (onEdge : P → K) {s t : P → ℤˣ} (h : ∀ p, t p = -1 → s p = -1)
    (he : ∀ e, signSum onEdge s e = signSum onEdge t e) : s = t := by
  by_contra hne
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  refine (he (onEdge p)).not_lt (Finset.sum_lt_sum (fun q _ => ?_) ⟨p, by simp, ?_⟩)
  · rcases Int.units_eq_one_or (t q) with ht | ht
    · rcases Int.units_eq_one_or (s q) with hs | hs <;> simp [ht, hs]
    · simp [ht, h q ht]
  · rcases Int.units_eq_one_or (t p) with ht | ht
    · rcases Int.units_eq_one_or (s p) with hs | hs
      · exact absurd (hs.trans ht.symm) hp
      · simp [ht, hs]
    · exact absurd ((h p ht).trans ht.symm) hp

end Count

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The ends in the pieces that are negative in every compatible state without bad arcs: those
over a negative end of `α`, those over the same point as a forced one, and the other end of an
arc whose chosen end `(i, b k i)` is forced. -/
inductive IsForcedMinus (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured)
    (b : ∀ k, Fin (β k).numArcs → Bool) : ∀ k, (β k).End → Prop
  | boundary {k p q} :
      G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj → α.state q = -1 →
        IsForcedMinus α β b k p
  | glue {k p k' p'} : IsForcedMinus α β b k p →
      G.thickProj k ((β k).endPoint p).proj = G.thickProj k' ((β k').endPoint p').proj →
        IsForcedMinus α β b k' p'
  | across {k i} : IsForcedMinus α β b k (i, b k i) → IsForcedMinus α β b k (i, !b k i)

variable {G}

/-- No arc has a negative chosen end and a positive other end. -/
def HasNoBadArc {β : ∀ k, Tangle (G.piece k).punctured} (b : ∀ k, Fin (β k).numArcs → Bool)
    (s : ∀ k, (β k).End → ℤˣ) : Prop :=
  ∀ k i, ¬(s k (i, b k i) = -1 ∧ s k (i, !b k i) = 1)

variable {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  {b : ∀ k, Fin (β k).numArcs → Bool}

/-- A compatible state without bad arcs is negative on the forced ends. -/
theorem IsCompatibleState.eq_neg_one_of_isForcedMinus {s : ∀ k, (β k).End → ℤˣ}
    (hs : G.IsCompatibleState α β s) (hbad : HasNoBadArc b s) {k : Fin G.numPieces}
    {p : (β k).End} (h : G.IsForcedMinus α β b k p) : s k p = -1 := by
  induction h with
  | boundary he hq => exact (hs.2 _ _ _ he).trans hq
  | glue _ he ih => exact (hs.1 _ _ _ _ he).symm.trans ih
  | across _ ih => exact (Int.units_eq_one_or _).resolve_left fun h1 => hbad _ _ ⟨ih, h1⟩

end SurfaceGluing

end Canon
