/-
The prism operator on singular chains.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Published2.Prism.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.Basic

/-!
# The prism operator on singular chains

The prism `I × Δⁿ` over the standard simplex is cut into `n + 1` simplices of dimension `n + 1`,
which climb from the bottom to the top.  With this subdivision a homotopy from `f` to `g` gives an
operator from singular `n`-chains to singular `(n + 1)`-chains, the prism operator, which is a chain
homotopy between the maps induced by `f` and `g`.

## Main definitions

* `Published2.SingularHomology.prismSimplex t`: the affine simplex of the prism `I × Δⁿ` with a
  given list `t` of vertices.
* `Published2.SingularHomology.prismOperator R F n`: the prism operator of a homotopy `F`.
-/

open CategoryTheory Opposite Simplicial

universe v u

noncomputable section

namespace Published2.SingularHomology

/-- The simplex `[t₀, …, tₘ]` of the prism `I × Δⁿ` whose vertices `tⱼ` are vertices of the prism,
as an affine map from the standard `m`-simplex.  The pair `(0, k)` stands for the vertex of the
bottom `0 × Δⁿ` over the vertex `k` of `Δⁿ`, and `(1, k)` for the vertex of the top above it.  So the
height of a point, its coordinate in `I`, is the sum of its barycentric coordinates at the vertices
`tⱼ` of the top.

See more: standard textbooks
Convention: the interval is the first factor of the prism, as in Mathlib's homotopies; vertices may be repeated. -/
def prismSimplex {m n : ℕ} (t : Fin (m + 1) → Fin 2 × Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (m + 1)), unitInterval × stdSimplex ℝ (Fin (n + 1))) where
  toFun s := (⟨stdSimplex.map (Prod.fst ∘ t) s 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩,
    stdSimplex.map (Prod.snd ∘ t) s)
  continuous_toFun := (((continuous_apply 1).comp (continuous_subtype_val.comp
    (stdSimplex.continuous_map _))).subtype_mk _).prodMk (stdSimplex.continuous_map _)

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X, Y)}

/-- The **prism operator** of a homotopy `F : I × X → Y` from `f` to `g`: the linear map from
singular `n`-chains of `X` to singular `(n + 1)`-chains of `Y` that sends a singular simplex
`s : Δⁿ → X` to the sum over `i = 0, …, n` of `(-1) ^ i` times the composite `F ∘ (1 × s)`, a map
from the prism `I × Δⁿ` to `Y`, restricted to the simplex `[v₀, …, vᵢ, wᵢ, …, wₙ]`.  Here `vₖ` and
`wₖ` are the vertices of the bottom and of the top of the prism.

See more: standard textbooks
Convention: coefficients in a commutative ring, the integers being the case of the source; the interval is the first factor, as in Mathlib's homotopies. -/
def prismOperator (F : f.Homotopy g) (n : ℕ) :
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n →ₗ[R]
      ((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).X (n + 1) :=
  (Finsupp.linearCombination R fun s => Prism.operator
    (fun t => Finsupp.single (((TopCat.of Y).toSSetObjEquiv (op ⦋n + 1⦌)).symm
      (F.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap
        ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s)).comp (prismSimplex t)))) 1)
    (fun k => (0, k)) (fun k => (1, k)) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of Y)) _⦋n + 1⦌ →₀ R))

end Published2.SingularHomology
