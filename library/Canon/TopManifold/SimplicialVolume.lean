/-
The simplicial volume (Gromov's invariant) of an oriented manifold with boundary.
-/
import Canon.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# The simplicial volume of a manifold with boundary

The real singular chains of a space carry the `ℓ¹` norm, the sum of the absolute values of the
coefficients.  For a pair `(A, B)` the norm of a chain of `A` relative to `B` leaves out the
singular simplices that lie in `B`, so it is a norm on the relative chains; the norm of a class
of `H_k(A, B; ℝ)` is the infimum of the norms of the relative cycles which represent it.  The
simplicial volume of an oriented manifold `M` with boundary is the norm of its relative
fundamental class in `H_n(M, ∂M; ℝ)`.

## Main definitions

* `AlgebraicTopology.relativeChainNorm A B k c`: the norm relative to `B` of a real chain `c`.
* `AlgebraicTopology.relativeHomology.gromovNorm A B h k γ`: the norm of a class `γ` of
  `H_k(A, B; ℝ)`.
* `TopManifold.simplicialVolume μ`: the simplicial volume of a manifold with boundary, for an
  orientation `μ` of its interior.
-/

universe u v

namespace AlgebraicTopology

open CategoryTheory Opposite Simplicial Set

variable {X : Type u} [TopologicalSpace X]

/-- The singular `k`-chain `c` of the subspace `A`, with coefficients in `R`, is a cycle modulo
the subset `B` of `A`: its image in the relative chains `S_k(A; R) / S_k(B; R)` is killed by the
differential. -/
def IsCycleModulo (R : Type v) [CommRing R] (A B : Set X) (h : B ⊆ A) (k : ℕ)
    (c : (singularChainComplexB R A).X k) : Prop :=
  IsCycle R (relativeChainComplex R A B h) k (((toRelativeChainComplex R A B h).f k).hom c)

/-- The class in `H_k(A, B; R)` of a singular `k`-chain `c` of the subspace `A` which is a cycle
modulo `B`: the homology class of the image of `c` in the relative chains.  For a chain that is
not a cycle modulo `B` the value is `0`. -/
noncomputable def relativeHomology.ofChain (R : Type v) [CommRing R] (A B : Set X) (h : B ⊆ A)
    (k : ℕ) (c : (singularChainComplexB R A).X k) : relativeHomology R A B h k :=
  cycleClass R (relativeChainComplex R A B h) k (((toRelativeChainComplex R A B h).f k).hom c)

/-- The norm, relative to a subset `B`, of a real singular `k`-chain `c = ∑ r_σ σ` of a subspace
`A`: the sum of the absolute values `|r_σ|` of the coefficients of the singular simplices `σ`
that do not lie in `B`.  It only depends on the class of `c` modulo the chains of `B`. -/
noncomputable def relativeChainNorm (A B : Set X) (k : ℕ)
    (c : (singularChainComplexB ℝ A).X k) : ℝ :=
  open Classical in
  (singularChainLinearEquivFinsupp ℝ A k c).sum fun σ r =>
    if ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌) σ t : A) : X) ∈ B then 0 else |r|

/-- The norm of a class `γ` of the relative singular homology `H_k(A, B; ℝ)` with real
coefficients: the infimum of the norms relative to `B` of the real chains of `A` that are
cycles modulo `B` and represent `γ`. -/
noncomputable def relativeHomology.gromovNorm (A B : Set X) (h : B ⊆ A) (k : ℕ)
    (γ : relativeHomology ℝ A B h k) : ℝ :=
  sInf {r | ∃ c : (singularChainComplexB ℝ A).X k, IsCycleModulo ℝ A B h k c ∧
    relativeHomology.ofChain ℝ A B h k c = γ ∧ relativeChainNorm A B k c = r}

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology Set

/-- The **simplicial volume** (Gromov's invariant) `‖[M, ∂M]‖` of a manifold `M` of dimension
`n` with boundary `∂M`, for an orientation `μ` of the interior `M ∖ ∂M`: the norm of the
relative fundamental class of `M` in `H_n(M, ∂M; ℝ)`.  Here the norm of a class of
`H_n(M, ∂M; ℝ)` is the infimum of the norms of the real singular chains of `M` which are cycles
modulo `∂M` and represent it, the norm of a chain being the sum of the absolute values of the
coefficients of its singular simplices that do not lie in `∂M`; and the relative fundamental
class with real coefficients is the class of an integral chain `c₀`, a cycle modulo `∂M` whose
class in `H_n(M, ∂M; ℤ)` restricts to `μ_x` at every interior point `x`, read with real
coefficients.  For a compact manifold there is exactly one such class; in general the value is
the infimum of the norms of these classes, and `0` if there is none.

See more: thurston-gt3m-notes p.147
See more: thurston-gt3m-notes p.147
Convention: real singular chains; μ is an integral orientation of the interior (TopManifold.ROrientation ℤ); ∂M is TopManifold.manifoldBoundary, empty in dimension 0. M may be any space: if not compact, the value is the infimum over all relative fundamental classes for μ, or 0 if none exists. -/
noncomputable def simplicialVolume {n : ℕ} {M : Type u} [TopologicalSpace M]
    (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ) : ℝ :=
  sInf {r | ∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X n,
    IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀ ∧
    IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) ∧
    relativeHomology.gromovNorm univ (manifoldBoundary n M) (subset_univ _) n
      (relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c₀)) = r}

end TopManifold
