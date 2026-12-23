import Canon.Published2.StructuredTangle.Space
import Canon.Tangle.Higher.Point

/-!
# The point as a tangle with a tangential structure

The origin of `ℝ^r × ℝ^e`, spread out along the remaining `n` directions, has the base plane
`ℝ^r × ℝ^e × 0` as its normal plane everywhere.  So a point `p` of `P` over this plane gives it a
`(P, θ)`-structure, the constant lift.

## Main definitions

* `Published2.StructuredTangle.Simplex.point p hp k l`: the constant family of points.
* `Published2.StructuredTangle.point p hp`: the point as an `e`-morphism.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle

namespace Published2.StructuredTangle

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- The **constant family of points** with the structure `p`, a point of `P` over the base plane
`ℝ^r × ℝ^e × 0`, at the level `k` over the extended `l`-simplex: the plane `0 × 0 × ℝ^n` in the box
that the standard intervals span, with the constant lift `p` of its normal planes.

See more: ayala-francis-cobordism-hypothesis p.22
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: the first source has the framed tangles, the second allows any structure; manifold and intervals are those of the framed point of the library. -/
noncomputable def Simplex.point (p : P) (hp : θ p = basePoint r e n) (k : Fin (e + n) → ℕ) (l : ℕ) :
    Simplex θ k l where
  toPBordSimplex := (TangSimplex.point r e n k l).toPBordSimplex
  struct s :=
    { isSubmanifold := ((TangSimplex.point r e n k l).framing s).isSubmanifold
      lift := ContinuousMap.const _ p
      lift_gauss x := (congrArg RealGrassmannian.toSubmodule hp).trans
        (((TangSimplex.point r e n k l).framing s).map_zero x) }
  continuous_struct := continuous_const

/-- The **point with the structure `p`** in the space of tangles with a `(P, θ)`-structure, for a
point `p` of `P` over the base plane: a vertex of the level `(1, …, 1, 0, …, 0)` with `e` ones, an
`e`-morphism.  For `e = 0` it is an object, the origin of `ℝ^r` with the structure `p`; for `r = 0`
it is the origin of `ℝ^e`, the generator in the tangle hypothesis.

See more: ayala-francis-cobordism-hypothesis p.22
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: the first source has the framed tangles, the second allows any structure; the point lies between two intervals in each of the first `e` directions, as the framed point of the library. -/
noncomputable def point (p : P) (hp : θ p = basePoint r e n) :
    ((space θ).obj (op (HigherCat.cellIndex (e + n) e))) _⦋0⦌ :=
  Simplex.point p hp _ 0

end Published2.StructuredTangle
