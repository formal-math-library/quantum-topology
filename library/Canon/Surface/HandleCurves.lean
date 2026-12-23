import Canon.Surface.Basic
import Canon.Surface.CrossOnce
import Canon.Surface.Curve
import Mathlib.Data.Fin.SuccPred
import Mathlib.Topology.Connected.Clopen

/-!
# Curves along the handles of a closed surface

Lyubashenko's figure shows, for each handle of a surface, the loop round its hole, the two
meridians through the hole on either side, and a curve joining each handle to the next. The two
meridians of the first handle are one curve.

## Main definitions

* `Surface.IsHandleCurves a b c e`: these curves on a closed surface.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The subsets `a j`, `b j`, `e j` for the `n + 1` handles and `c j` for the `n` pairs of
neighbours are **handle curves** on the closed surface `X` of genus `n + 1`: simple closed
curves, the meridians `a j` and `e j` crossing the loop `b j` once, the joining curve `c j`
crossing `b j` and `b (j + 1)` once, all other pairs disjoint, except that `e 0 = a 0`. Either
side of the handles is a row of pants: `a j`, `c j` and `a (j + 1)`, and likewise `e j`, `c j`
and `e (j + 1)`, cut off a piece that none of the meridians and joining curves meets.

The figure is drawn on a surface with a hole, at the end beyond the last handle. On the closed
surface the two meridians of the last handle are one up to isotopy, the relation (G) that the
source adds for closed surfaces, and so may here be two parallel curves; in particular so for two
handles. At a handle between the first and the last the two rows of pants keep them apart.

See more: lyubashenko-invariants-mcg p.45
See more: lyubashenko-invariants-mcg p.48
Convention: read on the closed surface of 6.4.2, where relation (G) makes the last handle's meridians isotopic, so parallel for two handles; `a`, `b`, `c`, `e` are Figure 2's `d`, `b`, `a`, `e`, counted from `0`; a figure up to homeomorphism is given by crossings and pieces cut off; curves are unoriented sets. -/
structure IsHandleCurves (a b : Fin (n + 1) → Set X) (c : Fin n → Set X)
    (e : Fin (n + 1) → Set X) : Prop where
  /-- The surface is closed of genus `n + 1`. -/
  isOfType : IsOfType X (n + 1) 0 0
  /-- The meridians on the first side and the loops are simple closed curves. -/
  isSimpleClosedCurve_ab : ∀ j, IsSimpleClosedCurve (a j) ∧ IsSimpleClosedCurve (b j)
  /-- The joining curves are simple closed curves. -/
  isSimpleClosedCurve_c : ∀ j, IsSimpleClosedCurve (c j)
  /-- The meridians on the second side are simple closed curves. -/
  isSimpleClosedCurve_e : ∀ j, IsSimpleClosedCurve (e j)
  /-- The first handle has one meridian. -/
  e_zero : e 0 = a 0
  /-- A meridian crosses its loop once. -/
  crossOnce_ab : ∀ j, CrossOnce (a j) (b j)
  /-- A meridian of the second side crosses its loop once. -/
  crossOnce_eb : ∀ j, CrossOnce (e j) (b j)
  /-- A joining curve crosses the loops of its two handles once. -/
  crossOnce_cb : ∀ j, CrossOnce (c j) (b j.castSucc) ∧ CrossOnce (c j) (b j.succ)
  /-- Curves of two different handles are disjoint. -/
  disjoint_handles : ∀ j j', j ≠ j' →
    Disjoint (a j) (a j') ∧ Disjoint (a j) (b j') ∧ Disjoint (b j) (b j') ∧
      Disjoint (e j) (a j') ∧ Disjoint (e j) (b j') ∧ Disjoint (e j) (e j')
  /-- The two meridians of a later handle are disjoint. -/
  disjoint_ae : ∀ j, j ≠ 0 → Disjoint (a j) (e j)
  /-- A joining curve misses the meridians and the other loops. -/
  disjoint_c : ∀ j, (∀ j', Disjoint (c j) (a j') ∧ Disjoint (c j) (e j')) ∧
    ∀ j', j' ≠ j.castSucc → j' ≠ j.succ → Disjoint (c j) (b j')
  /-- Two joining curves are disjoint. -/
  disjoint_cc : ∀ j j', j ≠ j' → Disjoint (c j) (c j')
  /-- Neighbouring meridians on the first side and their joining curve cut off a piece met by no
  meridian and no joining curve. -/
  pants_a : ∀ j : Fin n, ∃ x ∉ a j.castSucc ∪ c j ∪ a j.succ,
    Disjoint (connectedComponentIn (a j.castSucc ∪ c j ∪ a j.succ)ᶜ x)
      ((⋃ i, a i ∪ e i) ∪ ⋃ i, c i)
  /-- The same on the second side. -/
  pants_e : ∀ j : Fin n, ∃ x ∉ e j.castSucc ∪ c j ∪ e j.succ,
    Disjoint (connectedComponentIn (e j.castSucc ∪ c j ∪ e j.succ)ᶜ x)
      ((⋃ i, a i ∪ e i) ∪ ⋃ i, c i)

end Surface
