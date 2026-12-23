/-
Smooth isotopy, relative to the end points, of links with arc components.
-/
import Canon.Clasper.Link

/-!
# Isotopy of links with arcs

A link of a pattern (`Clasper.Link`) is a proper smooth embedding of finitely many intervals and
circles in a manifold with boundary; the pattern says where the end points of the intervals lie.
Two such links are isotopic relative to their end points if one of them can be deformed into the
other through links of the same pattern.  For links without arcs this is the isotopy of closed
links of `Knot.Link.IsotopicB`, and for tangles in a ball it is isotopy that fixes the boundary.

## Main definitions

* `Published3.ProperLink.IsIsotopy`: a smooth one-parameter family of links of one pattern.
* `Published3.ProperLink.Isotopic`: two links are joined by such a family.
-/

open scoped Manifold ContDiff

namespace Published3.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- The family `F u` of links of the pattern `(a, c, P)`, indexed by the real numbers `u`, is a
*smooth isotopy*: each arc and each circle of `F u` depends smoothly on `u` jointly with the
parameter of the curve.  All members are embedded and have the same end points, the points of the
pattern `P`, so these do not move.

See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.418
Convention: the parameter of the family runs over the whole real line; the links may have arcs, whose end points stay fixed, as for tangles. -/
structure IsIsotopy (F : ℝ → Clasper.Link I M P c) : Prop where
  /-- The arcs depend smoothly on the time and the point of the interval jointly. -/
  contMDiff_arc : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) I ∞
    fun p : ℝ × Set.Icc (0 : ℝ) 1 => (F p.1).arc i p.2
  /-- The circles depend smoothly on the time and the parameter of the circle jointly. -/
  contMDiff_circle : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
    fun p : ℝ × ℝ => (F p.1).toFun j p.2

/-- Two links of the same pattern are *isotopic* relative to their end points: a smooth isotopy
is at the first link at the time `0` and at the second link at the time `1`.  Components keep
their labels and their orientations.

See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.418
Convention: the two links sit at the times `0` and `1` of a family over the real line; a smooth family over any interval reduces to this by a smooth change of the time. -/
def Isotopic (γ γ' : Clasper.Link I M P c) : Prop :=
  ∃ F : ℝ → Clasper.Link I M P c, IsIsotopy F ∧ F 0 = γ ∧ F 1 = γ'

end Published3.ProperLink
