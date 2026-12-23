/-
The local model of a finger move of one surface across another in a 4-manifold.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Finger moves of surfaces in 4-manifolds

A finger move pushes a surface `B` in a 4-manifold along an arc from `B` to a surface `A`, and a
little further, across `A`.  Near the arc everything looks like one picture of `ℝ⁴`.  In three of
the coordinates `B` is a plane and `A` is a line parallel to it, which the fourth coordinate
sweeps out to a surface; the finger is a bump of the plane that passes through the line.  So the
move adds two points of intersection of the surfaces.

## Main definitions

* `Published3.FourManifold.IsFingerProfile φ`: the function `φ` of a plane is the height of a
  finger.
* `Published3.FourManifold.IsFingerChart A B C φ e`: in the chart `e` the surface `C` is the
  surface `B` with a finger of profile `φ` pushed across `A`.
-/

open Set Topology

namespace Published3.FourManifold

/-- The function `φ` of a plane is a **finger profile**: it is continuous, it vanishes off a
compact set, and on the real axis it passes the height `1` upwards at one point `a` and downwards
at a later point `b`, and at no other point.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Schneiderman, Introduction to Whitney towers, arXiv:2012.01475, Section 1.2, finger
moves)
Convention: the line that the finger passes is put at the height `1` over the real axis. -/
structure IsFingerProfile (φ : ℂ → ℝ) : Prop where
  /-- The profile is continuous. -/
  continuous : Continuous φ
  /-- The profile vanishes off a compact set. -/
  hasCompactSupport : HasCompactSupport φ
  /-- On the real axis the profile is above `1` between two points, equal to `1` at these points
  and below `1` elsewhere. -/
  exists_interval : ∃ a b : ℝ, a < b ∧ {x : ℝ | 1 < φ x} = Ioo a b ∧ {x : ℝ | 1 ≤ φ x} = Icc a b

/-- The chart `e` of a 4-manifold `M` shows a **finger move**: the surface `C` is the surface `B`
with a finger pushed across the surface `A`.  In the coordinates `(z, w)` of the chart `B` is the
plane `w = 0`.  The surface `A` is the plane `im z = 0`, `re w = 1`; in the slice `im w = 0` it is
a line parallel to `B`.  The surface `C` is the graph `w = φ z` of a finger profile, a bump of `B`
in this slice through which the line passes.  Off the chart `C` is the same as `B`.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Singh, Distances between surfaces in 4-manifolds, arXiv:1905.00763, Definition 2.3,
finger moves; Kasprowski, Powell, Ray, Teichner, Embedding surfaces in 4-manifolds,
arXiv:2201.03961)
Convention: the surfaces are given as subsets of `M`; the chart is a neighbourhood of the guiding arc `z = 0`, `0 ≤ w ≤ 1` from `B` to `A`. -/
structure IsFingerChart {M : Type*} [TopologicalSpace M] (A B C : Set M) (φ : ℂ → ℝ)
    (e : ℂ × ℂ → M) : Prop where
  /-- The chart is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- The height of the finger is a finger profile. -/
  isFingerProfile : IsFingerProfile φ
  /-- In the chart `A` is the plane `im z = 0`, `re w = 1`. -/
  mem_crossed : ∀ z w, e (z, w) ∈ A ↔ z.im = 0 ∧ w.re = 1
  /-- In the chart `B` is the plane `w = 0`. -/
  mem_before : ∀ z w, e (z, w) ∈ B ↔ w = 0
  /-- In the chart `C` is the graph of the profile. -/
  mem_after : ∀ z w, e (z, w) ∈ C ↔ w = φ z
  /-- Off the chart nothing is moved. -/
  mem_iff_of_notMem_range : ∀ p ∉ range e, p ∈ C ↔ p ∈ B

end Published3.FourManifold
