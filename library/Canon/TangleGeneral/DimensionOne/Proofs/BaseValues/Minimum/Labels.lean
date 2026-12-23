import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndLabels
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum

/-!
# The ends of an extremum carry the labels of its turn

The turning vectors on the vertical ends of the extremum of a turn are those of the labels of the
ends, so the framing of an outer face is the path of planes of these labels.

## Main results

* `TangleGeneral.DimensionOne.boxVector_endVector`: the turning vectors agree.
* `TangleGeneral.DimensionOne.framing_extremum_reindex_label`: the framing of the outer faces.
-/

open Metric HigherBord HigherTangle TangleGeneral.Generation
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ} {u : (Fin (l + 1) → ℝ) → Fin k → ℝ} {hu : ContDiff ℝ ∞ u}
  {ht : ℝ × (Fin (l + 1) → ℝ) → ℝ} {hh : ContDiff ℝ ∞ ht} {B : C(ExtSimplex l, Turn 0 k)}
  {hB : ∀ (s : ExtSimplex l) i,
    ((Turn.start (B s)).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc) =
      u s.1 i}

/-- **The turning vectors of the ends of the extremum of a turn are those of their labels.** -/
theorem boxVector_endVector (b : Bool) (s : ExtSimplex l) (t : unitInterval) :
    boxVector (endVector (Member.ofTurn u hu ht hh B hB) b s t) = endLine ((B s, b), t) := by
  have hs : startVector (Member.ofTurn u hu ht hh B hB) s =
      fun i ↦ ((B s).1 0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) :=
    ((Member.ofTurn u hu ht hh B hB).turn_zero s).symm
  unfold endVector endLine
  split_ifs with h
  · rw [hs]
    ext (i | i)
    · exact i.elim0
    · cases b <;> simp [boxVector_inr, endSign, upward, signOf, Pi.single_apply, add_comm]
      split_ifs <;> ring
  · exact boxVector_eq _

/-- **The outer faces of the extremum of a turn are framed by the labels of its ends**: at the
end on the side `b` the label is that of `b == up`. -/
theorem framing_extremum_reindex_label {kk : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (kk i + 1) →o Fin 2) (up : Bool)
    (h : ∀ (s : ExtSimplex l) i, |u s.1 i| ≤ 1) (hg : IsOuter g up) (s : ExtSimplex l)
    (t : unitInterval)
    (v : fibre ((extremum (Member.ofTurn u hu ht hh B hB) up h).reindex g).M s) :
    ∃ b : Bool, (∀ i : Fin k, v.1 (Sum.inr i.castSucc) = signOf b / 2 * u s.1 i) ∧
      (((extremum (Member.ofTurn u hu ht hh B hB) up h).reindex g).framing s).toFun v t =
        (endLabel (B s, b == up)).1.2 t := by
  obtain ⟨b, hb, he⟩ := framing_extremum_reindex _ up h g hg s t v
  refine ⟨b, hb, he.trans ((Curve.normalPlane_congr ?_).trans (endLabel_path _ t).symm)⟩
  exact boxVector_endVector _ s t

end TangleGeneral.DimensionOne
