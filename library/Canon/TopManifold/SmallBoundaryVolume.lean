/-
The simplicial volume with small boundary of an oriented manifold with boundary.
-/
import Canon.TopManifold.SimplicialVolume
import Mathlib.Data.ENNReal.Real

/-!
# The simplicial volume with small boundary

For a compact oriented manifold `M` of dimension `n + 1` and `ε > 0`, let `m ε` be the infimum of
the `ℓ¹` norms of the real relative fundamental cycles `z` of `M` whose boundary `∂z` has norm at
most `ε`.  It increases as `ε` decreases, and its limit at `0` is the simplicial volume with
small boundary.  It is the simplicial volume of a closed manifold, and for manifolds with
boundary it is the quantity that adds up under gluing along tori.

## Main definitions

* `TopManifold.smallBoundaryVolume μ`: the simplicial volume with small boundary of a manifold
  with boundary, for an orientation `μ` of its interior, an element of `[0, ∞]`.
-/

universe u

namespace TopManifold

open AlgebraicTopology Set

/-- The **simplicial volume with small boundary** of a manifold `M` of dimension `n + 1` with
boundary `∂M`, for an orientation `μ` of the interior: the limit, as `ε > 0` tends to `0`, of the
infimum `m ε` of the norms `∑ |aᵢ|` of the real singular chains `c = ∑ aᵢ σᵢ` of `M` that are
cycles modulo `∂M`, represent the relative fundamental class of `μ` in `H_{n+1}(M, ∂M; ℝ)` and
have a boundary `∂c` of norm at most `ε`.  As `m` increases when `ε` decreases, the limit is the
supremum of `m ε` over the positive `ε`.  It is `∞` when for some `ε` no such chain exists, as
when some boundary component is not null for the norm, or when `M` has no fundamental class.

See more: detcherry-kalfagianni-gromov-norm p.5
See more: thurston-gt3m-notes p.147
Convention: norms count every simplex, also those in ∂M; cycles need not be straightened; valued in [0, ∞], with value ⊤ where some m ε has no chain to range over; stated for every space, the sources' manifolds being compact, oriented, of dimension 3, with empty or toroidal boundary. -/
noncomputable def smallBoundaryVolume {n : ℕ} {M : Type u} [TopologicalSpace M]
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) : ENNReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε),
    ⨅ (c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1))
      (_ : IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
        (∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
          IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
          IsRelativeFundamentalClass μ
            (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _)
              (n + 1) c₀) ∧
          relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
            relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
              (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) ∧
        relativeChainNorm univ ∅ n
          (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) ≤ ε),
      ENNReal.ofReal (relativeChainNorm univ ∅ (n + 1) c)

end TopManifold
