/-
Proper arcs in a surface with boundary.
-/
import Canon.Manifold.PointsInward

/-!
# Proper arcs

A proper arc in a surface with boundary runs from the boundary to the boundary through the interior.
The arcs of this file are immersed, not only embedded, such as the arcs of a tangle diagram.

## Main definitions

* `Published2.ProperArc.IsProperArc I γ`: the curve `γ` on `[0, 1]` is a proper arc.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.ProperArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The curve `γ`, defined on `[0, 1]`, is a *proper arc* in the surface `S` with boundary: a smooth
immersed arc whose two ends lie on the boundary and all of whose other points lie in the interior,
and which meets the boundary transversally.  A proper arc may cross itself.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Petronio, Properly immersed curves in arbitrary surfaces via apparent contours on spines of
traversing flows, arXiv:2311.07221, Introduction
Convention: arcs are smooth, immersed and transverse to the boundary, which can be achieved by a homotopy; S is any smooth manifold with boundary, without marked points. -/
structure IsProperArc (γ : ℝ → S) : Prop where
  /-- The arc is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1)
  /-- The velocity vanishes nowhere. -/
  mfderivWithin_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0
  /-- The ends, and no other points, lie on the boundary. -/
  mem_boundary_iff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1
  /-- The velocity at the ends is not tangent to the boundary. -/
  notMem_boundaryTangentSpace : ∀ t ∈ ({0, 1} : Set ℝ),
    mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t (1 : ℝ) ∉ Manifold.boundaryTangentSpace I (γ t)

end Published2.ProperArc
