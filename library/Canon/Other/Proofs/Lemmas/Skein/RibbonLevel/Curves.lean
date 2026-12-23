import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Polygon
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Families of framed curves between stops

A ribbon graph with its coupons shrunk to points is a finite system of framed circles and arcs
from stops to stops. A family of such systems is given by functions of the time and the parameter;
its members are approximated by polygonal ribbon graphs.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands`: circles and arcs between stops.
* `Canon.Skein.RibbonLevel.Strands.Family.IsRibbon`: the times at which a family is a ribbon graph.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (κ Coupon) in
/-- The combinatorial part of a system of circles and arcs between stops. -/
structure Strands where
  /-- The number of circles. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numEdges : ℕ
  /-- The number of coupons. -/
  numCoupons : ℕ
  /-- The number of ends at the bottom. -/
  numBottom : ℕ
  /-- The number of ends at the top. -/
  numTop : ℕ
  /-- What the coupons carry. -/
  label : Fin numCoupons → CouponLabel κ Coupon
  /-- The ends at the bottom. -/
  bottom : Fin numBottom → TangleEnd κ
  /-- The ends at the top. -/
  top : Fin numTop → TangleEnd κ
  /-- The colours of the circles. -/
  loopColour : Fin numLoops → κ
  /-- The colours of the arcs. -/
  edgeColour : Fin numEdges → κ
  /-- Where the arcs begin. -/
  tail : Fin numEdges ≃ {a : Stop label numBottom numTop // stopArrives bottom top a = false}
  /-- Where the arcs finish. -/
  head : Fin numEdges ≃ {a : Stop label numBottom numTop // stopArrives bottom top a = true}
  colour_tail : ∀ i, edgeColour i = (stopEnd bottom top (tail i).1).1
  colour_head : ∀ i, edgeColour i = (stopEnd bottom top (head i).1).1

namespace Strands

variable (K : Strands κ Coupon)

/-- A family of framed curves: points and framing vectors as functions of the time and the
parameter, the bottom and the top being fixed. -/
structure Family where
  /-- The circles, of period one in the parameter. -/
  loop : Fin K.numLoops → ℝ × ℝ → Point × Point
  /-- The arcs, parametrised by `[0, 1]`. -/
  edge : Fin K.numEdges → ℝ × ℝ → Point × Point
  /-- The points of the coupons. -/
  coupon : Fin K.numCoupons → ℝ → Point
  /-- The level at the bottom. -/
  bottom : Level (Fin K.numBottom)
  /-- The level at the top. -/
  top : Level (Fin K.numTop)
  continuous_loop : ∀ i, Continuous (loop i)
  differentiable_loop : ∀ i s, Differentiable ℝ fun u => (loop i (s, u)).1
  continuous_deriv_loop : ∀ i,
    Continuous fun p : ℝ × ℝ => deriv (fun u => (loop i (p.1, u)).1) p.2
  periodic : ∀ i s t, loop i (s, t + 1) = loop i (s, t)
  continuous_edge : ∀ i, ContinuousOn (edge i) (univ ×ˢ Icc (0 : ℝ) 1)
  differentiable_edge : ∀ i s, DifferentiableOn ℝ (fun u => (edge i (s, u)).1) (Icc 0 1)
  continuous_deriv_edge : ∀ i, ContinuousOn
    (fun p : ℝ × ℝ => derivWithin (fun u => (edge i (p.1, u)).1) (Icc 0 1) p.2)
    (univ ×ˢ Icc (0 : ℝ) 1)
  continuous_coupon : ∀ c, Continuous (coupon c)

namespace Family

variable {K} (F : K.Family)

/-- The point and framing vector of a stop at a time: at a coupon that of a flat coupon. -/
def stopData (s : ℝ) : Stop K.label K.numBottom K.numTop → Point × Point
  | .inl p => (F.coupon p.1 s, !₂[if ((K.label p.1).portEnd p.2).2 then -1 else 1, 0, 0])
  | .inr (.inl i) => (!₂[(F.bottom i).1.1, -1, (F.bottom i).1.2],
      !₂[(F.bottom i).2.1, 0, (F.bottom i).2.2])
  | .inr (.inr j) => (!₂[(F.top j).1.1, 1, (F.top j).1.2], !₂[(F.top j).2.1, 0, (F.top j).2.2])

/-- A curve of the family at a time: the circles, then the arcs. -/
def curve (e : Fin K.numLoops ⊕ Fin K.numEdges) (s t : ℝ) : Point × Point :=
  Sum.elim F.loop F.edge e (s, t)

/-- The velocity of a curve. -/
def velocity : Fin K.numLoops ⊕ Fin K.numEdges → ℝ → ℝ → Point
  | .inl i, s, t => deriv (fun u => (F.loop i (s, u)).1) t
  | .inr i, s, t => derivWithin (fun u => (F.edge i (s, u)).1) (Icc 0 1) t

/-- The parameters of a curve, a circle being run through once. -/
def paramSet : Fin K.numLoops ⊕ Fin K.numEdges → Set ℝ :=
  Sum.elim (fun _ => Ico 0 1) fun _ => Icc 0 1

/-- The velocity of the arc at a stop, pointing away from it. -/
def outward (s : ℝ) (a : Stop K.label K.numBottom K.numTop) : Point :=
  if h : stopArrives K.bottom K.top a = true then -F.velocity (.inr (K.head.symm ⟨a, h⟩)) s 1
  else F.velocity (.inr (K.tail.symm ⟨a, by simpa using h⟩)) s 0

/-- At the time `s` the family is a ribbon graph whose coupons are points with the framings of
flat coupons: the curves meet only at coupons, their framings are nowhere tangent, and they leave
the coupons and the two faces strictly upwards or downwards, those of a coupon in their order. -/
structure IsRibbon (s : ℝ) : Prop where
  edge_zero : ∀ i, F.edge i (s, 0) = F.stopData s (K.tail i).1
  edge_one : ∀ i, F.edge i (s, 1) = F.stopData s (K.head i).1
  independent : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![F.velocity e s t, (F.curve e s t).2]
  embedded : ∀ e e', ∀ t ∈ paramSet e, ∀ t' ∈ paramSet e',
    (F.curve e s t).1 = (F.curve e' s t').1 → (e = e' ∧ t = t') ∨
      ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧ ∃ c, (F.curve e s t).1 = F.coupon c s ∧
        e.isRight ∧ e'.isRight)
  loop_ne_coupon : ∀ i t c, (F.loop i (s, t)).1 ≠ F.coupon c s
  edge_ne_coupon : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, (F.edge i (s, t)).1 ≠ F.coupon c s
  coupon_injective : Function.Injective fun c => F.coupon c s
  isLevel_bottom : IsLevel F.bottom
  isLevel_top : IsLevel F.top
  loop_mem : ∀ i t, (F.loop i (s, t)).1 1 ∈ Ioo (-1 : ℝ) 1
  edge_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (F.edge i (s, t)).1 1 ∈ Ioo (-1 : ℝ) 1
  coupon_mem : ∀ c, F.coupon c s 1 ∈ Ioo (-1 : ℝ) 1
  outward_bottom : ∀ c i, F.outward s (.inl ⟨c, .inl i⟩) 1 < 0
  outward_top : ∀ c j, 0 < F.outward s (.inl ⟨c, .inr j⟩) 1
  outward_start : ∀ i, 0 < F.outward s (.inr (.inl i)) 1
  outward_finish : ∀ j, F.outward s (.inr (.inr j)) 1 < 0
  order_bottom : ∀ c, StrictMono fun i : Fin (K.label c).bottom.length =>
    F.outward s (.inl ⟨c, .inl i⟩) 0 / -F.outward s (.inl ⟨c, .inl i⟩) 1
  order_top : ∀ c, StrictMono fun j : Fin (K.label c).top.length =>
    F.outward s (.inl ⟨c, .inr j⟩) 0 / F.outward s (.inl ⟨c, .inr j⟩) 1

end Family

end Strands

end Canon.Skein.RibbonLevel

end
