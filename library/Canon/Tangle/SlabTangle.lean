/-
(1,1)-tangles in the slab `ℝ² × [0, 1]` and their isotopy with fixed boundary.

Main declarations: `SlabTangle`, `SlabTangle.Isotopic`.
-/
import Canon.Tangle.Reparam
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# (1,1)-tangles in the slab

The slab is `ℝ² × [0, 1]`, its points being written `(x, y, z)` with `z ∈ [0, 1]`; the two
horizontal coordinates are unbounded.  A (1,1)-tangle with `c` circles is a proper smooth
embedding into the slab of the disjoint union `T` of one interval `[0, 1]` and `c` circles
`ℝ/ℤ` that carries `0` into the plane `z = 0` and `1` into the plane `z = 1`.

## Main definitions

* `SlabTangle c`: the (1,1)-tangles with `c` circles.
* `SlabTangle.Isotopic e e'`: up to a diffeomorphism of `T` that fixes the ends of the interval,
  `e` can be moved to `e'` through (1,1)-tangles without moving the boundary.
-/

open Set
open scoped ContDiff

/-- A (1,1)-tangle with `c` circles: a proper smooth embedding of the disjoint union of the
interval `[0, 1]` and `c` circles into `ℝ² × [0, 1]` that carries the end point `0` into
`ℝ² × {0}` and the end point `1` into `ℝ² × {1}`.

The interval is embedded by the restriction of `arc` to `[0, 1]`, and the `j`-th circle by the
`1`-periodic map `circle j`.  Proper means that the two end points of the interval are the only
points sent to the boundary planes; a one-to-one immersion of a compact manifold is an
embedding.

See more: murakami-murakami-colored-jones-volume p.3
Convention: circles are `ℝ/ℤ`, given by periodic lifts, and the interval map by a smooth extension to `ℝ`; the link minus an open interval is placed in the slab with one end in each plane, anywhere in it; no transversality to the planes is asked.
-/
structure SlabTangle (c : ℕ) where
  /-- The interval component; only its restriction to `[0, 1]` matters. -/
  arc : ℝ → ℝ × ℝ × ℝ
  /-- The circle components, as `1`-periodic maps. -/
  circle : Fin c → ℝ → ℝ × ℝ × ℝ
  arc_contDiff : ContDiff ℝ ∞ arc
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, deriv arc t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_injOn : InjOn arc (Icc 0 1)
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc t ≠ circle j t'
  arc_zero_height : (arc 0).2.2 = 0
  arc_one_height : (arc 1).2.2 = 1
  arc_height_mem : ∀ t ∈ Ioo (0 : ℝ) 1, (arc t).2.2 ∈ Ioo (0 : ℝ) 1
  circle_height_mem : ∀ j t, (circle j t).2.2 ∈ Ioo (0 : ℝ) 1

namespace SlabTangle

variable {c : ℕ}

/-- `D.IsReparametrization e`: `D` is `e ∘ φ` for a diffeomorphism `φ` of the interval and the
circles that fixes the end points `0` and `1` of the interval.  On the interval `φ` is increasing
and is given by a diffeomorphism of `ℝ` that fixes `0` and `1`.  It permutes the circles by `σ`,
and on each of them it is a diffeomorphism of `ℝ/ℤ`, with increasing lift `ψ` or, if it runs that
circle backwards, with lift `-ψ`. -/
def IsReparametrization (D e : SlabTangle c) : Prop :=
  (∃ φ : ℝ → ℝ, TangleB.IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, D.arc t = e.arc (φ t)) ∧
  ∃ σ : Equiv.Perm (Fin c), ∀ j, ∃ ψ : ℝ → ℝ,
    TangleB.IsIncrDiffeo ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ((∀ t, D.circle j t = e.circle (σ j) (ψ t)) ∨
        ∀ t, D.circle j t = e.circle (σ j) (-ψ t))

/-- Equivalence of (1,1)-tangles: `e` and `e'` are equivalent when there are a diffeomorphism `φ`
of the interval and the circles fixing both ends of the interval, and a smooth family `F s`,
`s ∈ [0, 1]`, of (1,1)-tangles, all with the boundary points of `e`, from `e` to `e' ∘ φ`.

The family is smooth as a map of the pair of `s ∈ [0, 1]` and the point of the interval or of a
circle.

See more: standard textbooks
Convention: `e` and `e'` have equally many circles, which is part of the type; the family is indexed by `ℝ`, and only its members with parameter in `[0, 1]` are constrained; proper means that interior goes to interior and boundary to boundary, with no transversality asked.
-/
def Isotopic (e e' : SlabTangle c) : Prop :=
  ∃ F : ℝ → SlabTangle c,
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (F p.1).arc p.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (F p.1).circle j p.2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (F s).arc 0 = e.arc 0 ∧ (F s).arc 1 = e.arc 1) ∧
    EqOn (F 0).arc e.arc (Icc 0 1) ∧ (F 0).circle = e.circle ∧
    (F 1).IsReparametrization e'

end SlabTangle
