import Canon.Other.Proofs.DiagramAlgebra.PlanarMatching
import Canon.Other.Proofs.Lemmas.LinkHomology.MatchingOrbits
import Canon.Other.Proofs.LinkHomology.BarNatan.Gluing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Smoothings of a tangle with numbered ends

The objects of Bar-Natan's categories of cobordisms: crossingless diagrams in a based disc whose
ends are numbered `0, …, n - 1` around the boundary circle. Abstract cobordisms only see which ends
are joined by arcs and the set of closed circles, so this is all that is recorded.
-/

namespace Canon.BarNatan

/-- A smoothing with `n` numbered ends on the circle: a finite set of closed circles together with
a crossingless perfect matching of the ends by arcs. With no ends it is a finite set of circles.



-/
structure Smoothing (n : ℕ) where
  /-- The closed circles. -/
  Circle : Type
  [circleFintype : Fintype Circle]
  [circleDecidableEq : DecidableEq Circle]
  /-- The arcs, as a planar matching of the ends. -/
  matching : PlanarMatching 0 n

instance {n : ℕ} (S : Smoothing n) : Fintype S.Circle := S.circleFintype

instance {n : ℕ} (S : Smoothing n) : DecidableEq S.Circle := S.circleDecidableEq

namespace Smoothing

variable {n : ℕ}

/-- The smoothing without ends that consists of the given circles. -/
abbrev ofCircles (C : Type) [Fintype C] [DecidableEq C] : Smoothing 0 where
  Circle := C
  matching := PlanarMatching.id 0

/-- The empty smoothing: no circles and no ends.

-/
abbrev empty : Smoothing 0 :=
  ofCircles (Fin 0)

/-- Adjoin a finite set of further circles. -/
abbrev addCircles (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] : Smoothing n where
  Circle := S.Circle ⊕ C
  matching := S.matching

/-- The other end of the arc at an end. -/
def otherEnd (M : PlanarMatching 0 n) (i : Fin n) : Fin n :=
  Sum.elim Fin.elim0 id (M.partner (.inr i))

lemma inr_otherEnd (M : PlanarMatching 0 n) (i : Fin n) :
    (Sum.inr (otherEnd M i) : Fin 0 ⊕ Fin n) = M.partner (.inr i) := by
  unfold otherEnd
  rcases M.partner (.inr i) with j | j
  · exact j.elim0
  · rfl

/-- The permutation that exchanges the two ends of each arc. -/
def arc (S : Smoothing n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (otherEnd S.matching) fun i =>
    Sum.inr_injective (α := Fin 0) <| by
      rw [inr_otherEnd, inr_otherEnd, PlanarMatching.partner_partner]

lemma arc_arc (S : Smoothing n) (i : Fin n) : S.arc (S.arc i) = i :=
  S.arc.left_inv i

lemma arc_ne (S : Smoothing n) (i : Fin n) : S.arc i ≠ i := fun h =>
  S.matching.partner_ne (.inr i) ((inr_otherEnd _ i).symm.trans (congr_arg Sum.inr h))

/-- No two arcs interleave. -/
lemma noncrossing (S : Smoothing n) (i j : Fin n) (h₁ : i < j) (h₂ : j < S.arc i) :
    ¬S.arc i < S.arc j := fun h₃ => by
  refine S.matching.noncrossing (.inr (S.arc j)) (.inr (S.arc i)) ?_
  rw [← inr_otherEnd, show otherEnd S.matching (S.arc j) = j from S.arc_arc j]
  rw [← inr_otherEnd, show otherEnd S.matching (S.arc i) = i from S.arc_arc i]
  simp only [PlanarMatching.boundaryPosition_inr]
  have a₁ : (i : ℕ) < j := h₁
  have a₂ : (j : ℕ) < S.arc i := h₂
  have a₃ : (S.arc i : ℕ) < S.arc j := h₃
  have a₄ := (S.arc j).isLt
  omega

variable (S : Smoothing n)

lemma arc_lt_of_between {i j : Fin n} (h₁ : i < j) (h₂ : j < S.arc i) :
    i < S.arc j ∧ S.arc j < S.arc i := by
  constructor
  · by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact S.noncrossing (S.arc j) i h (by rw [S.arc_arc]; exact h₁)
        (by rw [S.arc_arc]; exact h₂)
    · exact absurd (congr_arg S.arc h) (by rw [S.arc_arc]; exact h₂.ne)
  · rcases lt_trichotomy (S.arc j) (S.arc i) with h | h | h
    · exact h
    · exact absurd (S.arc.injective h) h₁.ne'
    · exact absurd h (S.noncrossing i j h₁ h₂)

/-- An arc of a crossingless matching joins ends of opposite parity. -/
lemma parity_arc (i : Fin n) : (decide ((S.arc i : ℕ) % 2 = 0)) = !decide ((i : ℕ) % 2 = 0) := by
  have main : ∀ i, i < S.arc i → Even ((Finset.Ioo i (S.arc i)).card) := by
    intro i _
    have h : ∑ _j ∈ Finset.Ioo i (S.arc i), (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun j _ => S.arc j) (fun _ _ => by decide)
        (fun j _ _ => S.arc_ne j)
        (fun j hj => by
          rw [Finset.mem_Ioo] at hj ⊢
          exact S.arc_lt_of_between hj.1 hj.2)
        fun j _ => S.arc_arc j
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact ZMod.natCast_eq_zero_iff_even.1 h
  rcases lt_or_gt_of_ne (S.arc_ne i) with h | h
  · have := main (S.arc i) (by rwa [S.arc_arc])
    rw [S.arc_arc, Fin.card_Ioo, Nat.even_iff] at this
    have h' : (S.arc i : ℕ) < i := h
    simp only [← decide_not, decide_eq_decide]
    omega
  · have := main i h
    rw [Fin.card_Ioo, Nat.even_iff] at this
    have h' : (i : ℕ) < S.arc i := h
    simp only [← decide_not, decide_eq_decide]
    omega

end Smoothing

end Canon.BarNatan
