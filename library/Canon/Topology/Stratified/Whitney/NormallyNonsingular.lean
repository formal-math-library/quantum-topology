/-
Normally nonsingular inclusions.
-/
import Canon.Topology.Stratified.Whitney

/-!
# Normally nonsingular inclusions

A closed subset of a stratified subspace of a manifold is normally nonsingular when it is cut out by
a submanifold transverse to the strata of a Whitney stratification.  It then has a tubular
neighbourhood: near the subset the space is a bundle of vector spaces.

## Main definitions

* `IsNormallyNonsingularInclusion`: a normally nonsingular inclusion of pure codimension `d`.
-/

open scoped Manifold ContDiff

universe u

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- For subsets `X ⊆ Y` of a smooth manifold `M`, with `Y` locally closed, `X` is **normally
nonsingular** in `Y` of pure codimension `d`: it is closed in `Y`, and `X = Y ∩ N` for a smooth
submanifold `N ⊆ M` of pure codimension `d` that is transverse to every stratum of some
stratification of `Y`, whose strata are smooth submanifolds of `M` and satisfy Whitney's condition
pairwise.

Whitney's condition gives `X` a tubular neighbourhood in `Y`: near `X`, the space `Y` is a bundle of
`d`-dimensional vector spaces over `X`.  Without it a transverse slice need not have one.  The
surface `x² + y² = t² x` in `ℝ³` is the union of the `t`-axis and a smooth surface, and the plane
`t = 0` is transverse to both and meets the surface in the origin alone, but near the origin the
surface is not a line: it contains a circle at every height `t ≠ 0`.  Nor need it have one if `Y` is
not locally closed, as varieties are: a half plane without a ray from a boundary point is no bundle
of lines near that point.

See more: decataldo-migliorini-decomposition p.86
Convention: the source says "some stratification"; Whitney's condition is asked of it, as by Goresky and MacPherson, whom the source follows. The manifold may be modelled on any normed space over a normed field; the source's case is that of complex varieties. -/
@[nolint unusedArguments]
def IsNormallyNonsingularInclusion [IsManifold 𝓘(𝕜, E) ∞ M] (Y X : Set M) (d : ℕ) : Prop :=
  IsLocallyClosed Y ∧ IsClosed (Subtype.val ⁻¹' X : Set Y) ∧
    ∃ (ι : Type u) (S : Stratification Y ι),
      (∀ α, IsSubmanifold 𝕜 E ∞ (Subtype.val '' (S.strat ⁻¹' {α}))) ∧
      (∀ α β, α ≠ β → WhitneyCondition 𝕜 E (Subtype.val '' (S.strat ⁻¹' {α}))
        (Subtype.val '' (S.strat ⁻¹' {β}))) ∧
      ∃ N : Set M, (∀ y ∈ N, IsSubmanifoldAt 𝕜 E ∞ d N y) ∧ X = Y ∩ N ∧
        ∀ α, IsTransverseTo 𝕜 E N (Subtype.val '' (S.strat ⁻¹' {α}))
