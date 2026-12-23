/-
The anomalous face, where all vertices of a diagram on a knot run together.
-/
import Canon.Published3.Jacobi.KnotFace

/-!
# The anomalous face

When all the vertices of a connected diagram run together at one point of the knot, the limit of
their relative positions is a configuration on the tangent line of the knot.  The integrals over
these faces do not cancel and give the anomaly.

## Main definition

* `Published3.KnotFace.total t s h`: the face on which all `t + s` vertices collide.
-/

namespace Published3

/-- The **anomalous face** of the configurations of `t` free points of space and `s ≥ 1` points on
a knot, on which all the vertices run together.  Its anchor is the first point on the knot.

See more: thurston-integral-expressions-vassiliev p.2; altschuler-freidel-vassiliev-knot-invariants p.10; poirier-configuration-space-integral p.12
Convention: for diagrams that are not connected the faces on which a union of components collapses are called anomalous too; here all vertices collapse. -/
def KnotFace.total (t s : ℕ) [NeZero s] (h : 2 ≤ t + s) : KnotFace t s where
  colliding := Finset.univ
  nontrivial := Finset.one_lt_card_iff_nontrivial.1 (h.trans_eq (by simp))
  anchor := Sum.inr 0
  anchor_mem := Finset.mem_univ _
  isRight_anchor := fun _ _ => rfl

end Published3
