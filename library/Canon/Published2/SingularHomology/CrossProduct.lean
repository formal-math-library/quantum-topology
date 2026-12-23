/-
The cross product of singular chains.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Published2.Shuffle
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cross product of singular chains

The product of a singular `p`-simplex of `X` and a singular `q`-simplex of `Y` is a map from
`Δᵖ × Δ^q` to `X × Y`.  The shuffles cut `Δᵖ × Δ^q` into simplices of dimension `p + q`, and the
cross product of the two singular simplices is the signed sum of the restrictions to them.

## Main definitions

* `Published2.SingularHomology.productSimplex t`: the affine simplex of `Δᵖ × Δ^q` with a given list
  `t` of vertices.
* `Published2.SingularHomology.crossProduct R p q`: the cross product of a `p`-chain of `X` and a
  `q`-chain of `Y`.
-/

open CategoryTheory Opposite Simplicial

universe v u

noncomputable section

namespace Published2.SingularHomology

/-- The simplex of `Δᵖ × Δ^q` with the vertices `t₀, …, tₘ`, as an affine map from the standard
`m`-simplex.  Each `tⱼ = (i, k)` is a vertex of the product, the pair of the vertex `i` of `Δᵖ` and
the vertex `k` of `Δ^q`.

See more: standard notion (Friedl, Algebraic Topology I–VI, Section 80.6; Druţu and Kapovich, Geometric Group
Theory (after Eilenberg and Mac Lane, 1953))
Convention: vertices may be repeated. -/
def productSimplex {m p q : ℕ} (t : Fin (m + 1) → Fin (p + 1) × Fin (q + 1)) :
    C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (p + 1)) × stdSimplex ℝ (Fin (q + 1))) where
  toFun z := (stdSimplex.map (Prod.fst ∘ t) z, stdSimplex.map (Prod.snd ∘ t) z)
  continuous_toFun := (stdSimplex.continuous_map _).prodMk (stdSimplex.continuous_map _)

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **cross product of singular chains**, or shuffle product: the bilinear map that sends a
singular simplex `σ : Δᵖ → X` and a singular simplex `τ : Δ^q → Y` to the sum over all shuffles
`s` of the sign of `s` times the restriction of `σ × τ : Δᵖ × Δ^q → X × Y` to the simplex of
dimension `p + q` whose vertices are listed by `s`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.68.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §80.6, Definition (2); Lurie, Kerodon,
Example 2.5.7.12; Miller, Lectures on Algebraic Topology, Theorem 7.2
See more: standard notion (Friedl, Algebraic Topology I–VI, Section 80.6; Druţu and Kapovich, Geometric Group
Theory (after Eilenberg and Mac Lane, 1953))
Convention: the Eilenberg–Zilber map is the one given by shuffles, with the signs of Eilenberg and Mac Lane. -/
def crossProduct (p q : ℕ) :
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X p →ₗ[R]
      ((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).X q →ₗ[R]
        ((TopCat.singularChainComplexOver R).obj (TopCat.of (X × Y))).X (p + q) :=
  (Finsupp.linearCombination R fun σ => Finsupp.linearCombination R fun τ =>
    ∑ s : Shuffle p q, Finsupp.single (((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋p + q⦌)).symm
      ((((TopCat.of X).toSSetObjEquiv (op ⦋p⦌) σ).prodMap
        ((TopCat.of Y).toSSetObjEquiv (op ⦋q⦌) τ)).comp (productSimplex s.1))) (s.sign : R) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌ →₀ R) →ₗ[R]
        ((TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋p + q⦌ →₀ R))

end Published2.SingularHomology
