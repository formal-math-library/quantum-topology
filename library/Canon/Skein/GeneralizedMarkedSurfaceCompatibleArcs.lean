/-
Compatible arcs in a bordered surface with marked points.
-/
import Canon.Skein.GeneralizedMarkedSurfaceEssentialArc

/-!
# Compatible arcs

Two arcs in a bordered surface with marked points `(S, M)`, each of them taken up to isotopy,
are compatible when they can be moved, by isotopies through arcs, to two curves which do not
meet in the interior of `S`; the two curves may have ends in common, which are marked points.
Ideal triangulations of `(S, M)` are built from arcs which are compatible with one another.

## Main definition

* `Skein.PointedSurface.AreCompatibleArcs S γ₁ γ₂`: the arcs `γ₁` and `γ₂` in the
  bordered surface with marked points `S` are compatible.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The arcs `γ₁` and `γ₂` in the bordered surface with marked points `(S, M)` are
**compatible**: some curve isotopic to `γ₁` and some curve isotopic to `γ₂` have no common point
in the interior of `S`, except for ends which they share.

An isotopy of arcs is a smooth map `h : [0, 1] × [0, 1] → S` such that for every `s` the curve
`t ↦ h (s, t)` is an arc in `(S, M)`, in the sense of
`Skein.PointedSurface.IsEssentialArc`; it moves the arc `t ↦ h (0, t)` to the arc
`t ↦ h (1, t)`. The condition asks for an isotopy `h₁` which starts at `γ₁` and an isotopy `h₂`
which starts at `γ₂`, such that the curves `c = h₁ (1, ·)` and `d = h₂ (1, ·)` which they reach
meet only as follows: whenever `c t = d t'`, this point lies on the boundary of `S`, or `t` and
`t'` are both ends of the interval `[0, 1]`, so that the point is an end of `c` and an end of
`d`. In particular `γ₁` and `γ₂` are arcs themselves.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: `(S, M)` is a `Skein.PointedSurface`, not asked to be compact or connected, with any number of marked points; the two arcs are given by parametrised curves, smooth immersions of `[0, 1]`, and isotopies are smooth families of arcs. -/
def AreCompatibleArcs (S : PointedSurface F) (γ₁ γ₂ : Set.Icc (0 : ℝ) 1 → F) : Prop :=
  ∃ h₁ h₂ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → F,
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h₁ ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h₂ ∧
    (∀ s, S.IsEssentialArc fun t => h₁ (s, t)) ∧ (∀ s, S.IsEssentialArc fun t => h₂ (s, t)) ∧
    (∀ t, h₁ (0, t) = γ₁ t) ∧ (∀ t, h₂ (0, t) = γ₂ t) ∧
    ∀ t t', h₁ (1, t) = h₂ (1, t') → h₁ (1, t) ∈ (𝓡∂ 2).boundary F ∨
      t ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) ∧ t' ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)

end Skein.PointedSurface
