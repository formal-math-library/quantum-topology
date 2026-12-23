/-
The boundary curves of the bands over the standard arcs of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.StandardArcs

/-!
# The curves `Φ₀`, `Φ₁`, `Φ₂`, `Φ₃` on the boundary of the thickened twice-punctured disc

Over each standard arc `α_i` of the twice-punctured disc `D` stands the band `α_i × [-1, 1]`, a
disc properly embedded in the thickened surface `D × [-1, 1]`.  Its boundary is a closed curve on
the boundary of the thickened surface, which Lê writes `Φ_i`.

## Main definitions

* `Skein.TwicePuncturedDisc.arcBoundaryCurve`: the curves `Φ₀`, `Φ₁`, `Φ₂`, `Φ₃`.
-/

open Set

namespace Skein.TwicePuncturedDisc

/-- The curve `Φ_i = ∂(α_i × [-1, 1]) = (α_i × {-1, 1}) ∪ (∂α_i × [-1, 1])` in the thickened
twice-punctured disc `D × [-1, 1]`, for the standard arc `α_i = standardArc i` of `D`: the two
copies of the arc at the heights `-1` and `1`, joined by the two vertical segments over the end
points `∂α_i` of the arc, which are its points on the boundary circles of `D`.

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.11
Convention: points of the thickened disc are pairs `(p, t)` of a point `p` of the plane `EuclideanSpace ℝ (Fin 2)` and a height `t`; the end points `∂α_i` are the points of `α_i` on the frontier of `D`; adding the curve to a link `L` is the union `L ∪ arcBoundaryCurve i`. -/
def arcBoundaryCurve (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  standardArc i ×ˢ {-1, 1} ∪ (standardArc i ∩ frontier twicePuncturedDisc) ×ˢ Icc (-1) 1

end Skein.TwicePuncturedDisc
