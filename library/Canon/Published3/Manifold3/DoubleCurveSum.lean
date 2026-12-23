/-
The double curve sum of two oriented surfaces in a 3-manifold.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Data.Sign.Basic

/-!
# Double curve sums

Two oriented surfaces in an oriented 3-manifold that cross transversely can be cut along their
common curves and pasted in the only other way that respects the orientations. The result is an
oriented surface without double curves.

## Main definitions

* `Published3.IsDoubleCurveSum S T P`: the surface `P` is a double curve sum of `S` and `T`.
-/

open Set Topology

namespace Published3

/-- A product neighbourhood of the common curves of the surfaces `f` and `g`, which shows that they
are in general position: in the two coordinates `a`, `b` across a common curve the first surface is
the line `a = 0` and the second one is the line `b = 0`, and `a` and `b` grow along the positive
normals of the two surfaces.

See more: juhasz-floer-homology-surface p.39
Convention: the neighbourhood is given with its two coordinates; it exists for compact surfaces in general position. -/
structure DoubleCurveTube {X F G : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [TopologicalSpace G] {f : C(F, X)} {g : C(G, X)} (S : f.Bicollar) (T : g.Bicollar) where
  /-- The map of the product of the common curves with the plane. -/
  toFun : (range f ∩ range g : Set X) × ℝ × ℝ → X
  /-- The product is openly embedded. -/
  isOpenEmbedding : IsOpenEmbedding toFun
  /-- The map extends the inclusion of the common curves. -/
  zero : ∀ p, toFun (p, 0, 0) = p
  /-- The first surface is given by `a = 0`. -/
  mem_left : ∀ p a b, toFun (p, a, b) ∈ range f ↔ a = 0
  /-- The second surface is given by `b = 0`. -/
  mem_right : ∀ p a b, toFun (p, a, b) ∈ range g ↔ b = 0
  /-- Near the first surface `a` has the sign of the coordinate of its bicollar. -/
  sign_left : ∀ y, f y ∈ range toFun → ∀ᶠ r in 𝓝 (0 : ℝ),
    ∃ q, toFun q = S.toFun (y, r) ∧ SignType.sign q.2.1 = SignType.sign r
  /-- Near the second surface `b` has the sign of the coordinate of its bicollar. -/
  sign_right : ∀ y, g y ∈ range toFun → ∀ᶠ r in 𝓝 (0 : ℝ),
    ∃ q, toFun q = T.toFun (y, r) ∧ SignType.sign q.2.2 = SignType.sign r
  /-- The part of the neighbourhood that is cut out is closed. -/
  isClosed : IsClosed (toFun '' {q | |q.2.1| + |q.2.2| ≤ 1})

/-- The set `P` is a **double curve sum** of the oriented surfaces `f` and `g`, which are in general
position: the surface that is obtained by cutting them along their common curves and pasting them
with respect to their orientations. Outside a neighbourhood of the common curves `P` is the union of
the two surfaces. Near a common curve it consists of two strips: one joins the half of `f` on the
positive side of `g` with the half of `g` on the positive side of `f`, the other one joins the two
negative halves.

The orientations are given by the bicollars `S` and `T`, whose coordinate grows along the positive
normals of the surfaces.

See more: juhasz-floer-homology-surface p.39
Convention: f and g may be two-sided subspaces of any space, in the source they are surfaces in an oriented 3-manifold; the strips have corners, which are rounded off for smooth surfaces; P gets its orientation from f and g. -/
def IsDoubleCurveSum {X F G : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace G]
    {f : C(F, X)} {g : C(G, X)} (S : f.Bicollar) (T : g.Bicollar) (P : Set X) : Prop :=
  ∃ c : DoubleCurveTube S T, P = (range f ∪ range g) \ c.toFun '' {q | |q.2.1| + |q.2.2| < 1} ∪
    c.toFun '' {q | 0 ≤ q.2.1 * q.2.2 ∧ |q.2.1| + |q.2.2| = 1}

end Published3
