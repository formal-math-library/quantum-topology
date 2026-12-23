/-
Arcs that return to a curve on a surface from the side on which they left it.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.OrderClosed

/-!
# Returning arcs

Let `C` be a system of two-sided simple closed curves on a surface, such as the boundaries of the
discs of a system of meridian discs of a handlebody.  Another curve on the surface is cut by the
system into arcs.  One of these arcs is returning when its two ends lie on the same curve of the
system and on the same side of it.  The waves of a Heegaard diagram are such arcs.

## Main definition

* `Published2.ReturningArc.IsReturningArc C γ i a b`: the curve `γ` leaves the curve `C i` at the
  time `a` and returns to it, on the same side, at the time `b`.
-/

open Set Topology

namespace Published2.ReturningArc

/-- The part of the curve `γ` between the times `a` and `b` is a **returning arc** for the system of
simple closed curves `C` on the surface `F`: it starts and ends on the curve `C i`, meets no curve
of the system in between, and leaves `C i` on the side on which it comes back.  The last condition
says that an open annulus `S¹ × ℝ` around `C i = S¹ × {0}` contains the beginning and the end of the
arc in its half `S¹ × (0, ∞)`.

See more: standard textbooks
Convention: the arc may be homotopic to an arc of `C i`, which is excluded for a wave; the space `F` and the sets `C j` are arbitrary, but `C i` has an annulus around it. -/
structure IsReturningArc {F ι : Type*} [TopologicalSpace F] (C : ι → Set F) (γ : ℝ → F) (i : ι)
    (a b : ℝ) : Prop where
  /-- The arc has positive length. -/
  lt : a < b
  /-- The arc is continuous. -/
  continuousOn : ContinuousOn γ (Icc a b)
  /-- The arc starts on the curve `C i`. -/
  mem_left : γ a ∈ C i
  /-- The arc ends on the curve `C i`. -/
  mem_right : γ b ∈ C i
  /-- The arc meets no curve of the system in between. -/
  notMem : ∀ t ∈ Ioo a b, ∀ j, γ t ∉ C j
  /-- The two ends lie on the same side of `C i`. -/
  same_side : ∃ A : Circle × ℝ → F, IsOpenEmbedding A ∧ A '' {p | p.2 = 0} = C i ∧
    (∀ᶠ t in 𝓝[>] a, γ t ∈ A '' {p | 0 < p.2}) ∧ ∀ᶠ t in 𝓝[<] b, γ t ∈ A '' {p | 0 < p.2}

end Published2.ReturningArc
