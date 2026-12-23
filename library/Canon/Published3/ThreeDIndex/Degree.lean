/-
The degrees of the tetrahedron index and of the summands of the 3D index.
-/
import Canon.KnotResurgence.ThreeDIndex
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Degrees in the 3D index

The 3D index of an ideal triangulation is an infinite sum of Laurent series in `q ^ (1 / 2)`, and
its coefficients are found by truncation.  How many summands matter up to a given power is told by
their degrees, the lowest exponents that occur in them, which come from the degree of the
tetrahedron index.

## Main definitions

* `Published3.tetrahedronDegree`: the degree of the tetrahedron index.
* `Published3.summandDegree`: the degree of a summand of the 3D index.
-/

noncomputable section

namespace Published3

open TuraevViro

/-- The **degree `δ(m, e)` of the tetrahedron index** `I_Δ(m, e)`: the lowest exponent of `q` in it,
which is half of the lowest exponent of `q ^ (1 / 2)`.  The symmetric form `J_Δ(a, b, c)` of the
index has the degree `δ(b - c, a - b) - b / 2`.

See more: ghrs-1-efficient-triangulations p.17
See more: ghrs-1-efficient-triangulations p.24 -/
def tetrahedronDegree (m e : ℤ) : ℚ :=
  (ThreeDIndex.tetrahedronIndex m e).order / 2

/-- The **degree `δ(ϖ, k)` of a summand of the 3D index** of an ideal triangulation with one cusp,
for an oriented multicurve `ϖ` on the cusp: the lowest exponent of `q` in the summand at the weights
`k` of the edges other than the edge `e₀`, which is left out of the sum.

See more: ghrs-1-efficient-triangulations p.41
See more: ghrs-1-efficient-triangulations p.25
Convention: `k` is a function on all edges that vanishes at `e₀`. -/
def summandDegree {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (ϖ : T.NormalMulticurve)
    {e₀ : T.Edge} (k : {k : T.Edge → ℤ // k e₀ = 0}) : ℚ :=
  (T.indexSummand ϖ.turningNumber k).order / 2

end Published3

end
