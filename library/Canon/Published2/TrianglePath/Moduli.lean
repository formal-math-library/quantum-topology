/-
Holomorphic triangles for a path of families of almost complex structures.
-/
import Canon.FloerAnalysis.Triangle

/-!
# The parametrised moduli space of holomorphic triangles

Counting holomorphic triangles needs a family `J` of almost complex structures over the triangle.
Two such families are compared by a path `J_τ`, `0 ≤ τ ≤ 1`, from one to the other, and by the
triangles that are holomorphic for some `J_τ`, each taken with its parameter.

## Main definitions

* `Published2.TrianglePath.parametrizedModuli I J ψ`: the pairs `(τ, u)` of a parameter and a
  `J_τ`-holomorphic triangle in the class `ψ`.
-/

open scoped Manifold ContDiff

namespace Published2.TrianglePath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The *parametrised moduli space* of holomorphic triangles in the class `ψ` for a path `J_τ`,
`0 ≤ τ ≤ 1`, of families of almost complex structures over the triangle: the set of the pairs
`(τ, u)` in which `τ` lies in `[0, 1]` and `u` is a `J_τ`-holomorphic triangle in the class `ψ`.
It is the union of the moduli spaces of all the `J_τ`, and carries the topology of a subspace of
the product of the line with the space of continuous maps of the triangle.

See more: ozsvath-szabo-holomorphic-disks p.70
Convention: the union over `τ` is disjoint, each triangle keeping its parameter; the path is given for every real `τ` and only `0 ≤ τ ≤ 1` matters; any families of endomorphisms on a manifold and any three subsets are allowed. -/
def parametrizedModuli (J : ℝ → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    {Tα Tβ Tγ : Set X} {x y v : X} (ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v) :
    Set (ℝ × C(Metric.closedBall (0 : ℂ) 1, X)) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ FloerAnalysis.triangleModuli I (J p.1) ψ}

end Published2.TrianglePath
