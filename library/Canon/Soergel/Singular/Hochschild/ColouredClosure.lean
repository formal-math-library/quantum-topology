import Canon.Soergel.Singular.BraidComplex
import Canon.StatementNotions.WebsterWilliamson.DiagramStack

/-!
# The closure of a coloured braid

A coloured braid is closable if its strands have the same colours at both ends. Then every component
of the closure has a colour, and the diagram of the closure is a labelled diagram.

## Main definitions

* `WebsterWilliamson.colouredClosure w h`: the diagram of the closure of a closable coloured braid.
-/

namespace WebsterWilliamson

open Soergel.Singular Braid.BraidGroup

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

theorem endColours_take_add_one (a : Fin w.length) :
    endColours (w.take (a + 1)) μ = endColours (w.take a) μ ∘ adjSwap n (w.get a).1 := by
  induction w generalizing μ with
  | nil => exact a.elim0
  | cons l w h =>
    induction a using Fin.cases with
    | zero => rfl
    | succ a => exact h a

/-- The colours of the edges of a closable braid do not change along the strands. -/
theorem endColours_nextEdge (h : endColours w μ = μ) (e : Fin (w.length + 1) × Fin n) :
    endColours (w.take (nextEdge w e).1) μ (nextEdge w e).2 = endColours (w.take e.1) μ e.2 := by
  obtain ⟨t, s⟩ := e
  induction t using Fin.lastCases with
  | last => simp [nextEdge, h, endColours]
  | cast a =>
    rw [show nextEdge w (a.castSucc, s) = (a.succ, adjSwap n (w.get a).1 s) by simp [nextEdge]]
    exact (congrFun (endColours_take_add_one a) _).trans
      (congrArg _ (Equiv.swap_apply_self _ _ _))

theorem endColours_eq_of_sameCycle (h : endColours w μ = μ) {e e' : Fin (w.length + 1) × Fin n}
    (he : (nextEdge w).SameCycle e e') :
    endColours (w.take e.1) μ e.2 = endColours (w.take e'.1) μ e'.2 := by
  obtain ⟨i, rfl⟩ := he.exists_nat_pow_eq
  induction i with
  | zero => rfl
  | succ i hi =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (hi ⟨i, rfl⟩).trans (endColours_nextEdge h _).symm

/-- The diagram of the closure of a closable coloured braid, for the braid of the word `w` whose
strand that starts at the place `s` has the colour `μ s`. Each edge has the colour of its strand.

See more: webster-williamson-geometric-construction-colored p.18
See more: webster-williamson-geometric-construction-colored p.6 -/
def colouredClosure (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ) : LabelledDiagram :=
  closedBraid w (Quotient.lift (fun e ↦ endColours (w.take e.1) μ e.2) fun _ _ ↦
    endColours_eq_of_sameCycle h)

end WebsterWilliamson
