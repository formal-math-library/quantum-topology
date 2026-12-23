/-
Gromov's simplicial volume of an open manifold, with locally finite chains.
-/
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.TopManifold.SimplicialVolume
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The simplicial volume of an open manifold

A manifold without boundary that is not compact has no fundamental class in ordinary homology,
but it has one in locally finite homology.  Gromov's simplicial volume of such a manifold is the
infimum of the `ℓ¹` norms of the locally finite fundamental cycles.

## Main definitions

* `TopManifold.IsLocallyFiniteFundamentalCycle μ c`: the coefficient function `c` is a locally
  finite fundamental cycle for the orientation `μ`.
* `TopManifold.openSimplicialVolume μ`: the infimum of their norms, an element of `[0, ∞]`.
-/

universe u

namespace TopManifold

open AlgebraicTopology Set

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The function `c` on the singular `(n + 1)`-simplices of `M` is a **locally finite fundamental
cycle** with real coefficients for the orientation `μ` of the manifold `M` without boundary:

* every compact set meets only finitely many simplices with non-zero coefficient;
* the boundary vanishes: at each `n`-simplex `τ` the coefficients of the simplices with a face
  `τ`, with the signs of the faces, add up to zero;
* at each point `x` the simplices through `x` form a finite chain whose class in
  `H_{n+1}(M, M ∖ {x}; ℝ)` is the image of the local orientation `μ_x`.

See more: standard textbooks
Convention: locally finite means that compact sets meet finitely many simplices of the support; the cycle is normalised by its restrictions to the points, which determine a class in locally finite homology of a manifold. -/
def IsLocallyFiniteFundamentalCycle (μ : ROrientation ℤ (n + 1) M)
    (c : C(stdSimplex ℝ (Fin (n + 2)), M) → ℝ) : Prop :=
  (∀ K : Set M, IsCompact K → {σ | c σ ≠ 0 ∧ (range σ ∩ K).Nonempty}.Finite) ∧
  (∀ τ : C(stdSimplex ℝ (Fin (n + 1)), M),
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
      ∑ᶠ σ ∈ {σ : C(stdSimplex ℝ (Fin (n + 2)), M) | σ.comp (stdFace i) = τ}, c σ = 0) ∧
  ∀ x : M, ∃ c₁ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
    IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) (n + 1) c₁ ∧
    relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) (n + 1) c₁ = (μ.toFun x).val ∧
    relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1)
        (∑ᶠ σ ∈ {σ : C(stdSimplex ℝ (Fin (n + 2)), M) | x ∈ range σ},
          c σ • singularChainComplexB.ofSimplex ℝ (n + 1)
            (corestrict σ univ fun _ => mem_univ _)) =
      relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₁)

/-- **Gromov's simplicial volume** of a manifold `M` without boundary, compact or not, for an
orientation `μ`: the infimum of the norms `∑ |c σ|` of the locally finite fundamental cycles, an
element of `[0, ∞]`; it is `∞` when none has finite norm.

See more: standard textbooks
Convention: valued in [0, ∞]; M is meant to be a manifold without boundary of dimension n + 1, and other spaces read as stated. -/
noncomputable def openSimplicialVolume (μ : ROrientation ℤ (n + 1) M) : ENNReal :=
  ⨅ (c : C(stdSimplex ℝ (Fin (n + 2)), M) → ℝ) (_ : IsLocallyFiniteFundamentalCycle μ c),
    ∑' σ, ENNReal.ofReal |c σ|

end TopManifold
