import Canon.Topology.Stratified.ThomMather
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe u v

/-- A stratification of `X`: a decomposition into strata `S_α = strat⁻¹{α}` that are nonempty,
locally closed and locally finite, with the axiom of the frontier (each `cl S_α` is a union of
strata). Finiteness is `[Finite ι]`. Regularity of strata is imposed by extensions.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered, prose
(reporting Goresky–MacPherson).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.1.1, unnumbered, prose.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose.
Catalogue: rt-def-stratification. -/
structure Stratification (X : Type u) [TopologicalSpace X] (ι : Type v) where
  /-- The stratum containing a point. -/
  strat : X → ι
  surjective_strat : Function.Surjective strat
  locallyFinite : LocallyFinite fun α => strat ⁻¹' {α}
  isLocallyClosed : ∀ α, IsLocallyClosed (strat ⁻¹' {α})
  frontier_axiom : ∀ α, ∃ T : Set ι, closure (strat ⁻¹' {α}) = strat ⁻¹' T

/-- A Goresky–MacPherson stratification of an `n`-dimensional pseudomanifold, in topological
form. Each stratum has a dimension `≤ n`, and the skeleta `X_k = ⋃_{dim α ≤ k} S_α` are closed. The
`n`-dimensional strata are dense, and no stratum has codimension `1`. The space is equisingular
along each stratum: every `x` has an open neighbourhood `U ≅ ℝ^{dim S_x} × c°(L)` with `L` compact
and stratified. This homeomorphism carries `U ∩ S_x` to `ℝ^k × {*}` and distinct strata of the
model to distinct strata. The space is Hausdorff, as pseudomanifolds are (PL or topological); the
core `Stratification` is not, since Zariski-topology stratifications are not Hausdorff. PL
structure and orientation are not imposed.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered, prose
(reporting Goresky–MacPherson).
Catalogue: rt-def-stratification. -/
structure PseudomanifoldStratification (X : Type u) [TopologicalSpace X] (ι : Type v) (n : ℕ)
    extends Stratification X ι where
  /-- The dimension of a stratum. -/
  dim : ι → ℕ
  dim_le : ∀ α, dim α ≤ n
  isClosed_skeleton : ∀ k, IsClosed (strat ⁻¹' {α | dim α ≤ k})
  dense_top : Dense (strat ⁻¹' {α | dim α = n})
  dim_add_one_ne : ∀ α, dim α + 1 ≠ n
  locallyConical : ∀ x, ∃ (U : Set X) (_ : IsOpen U) (_ : x ∈ U) (L : Type u)
    (_ : TopologicalSpace L) (_ : CompactSpace L) (κ : Type v) (SL : Stratification L κ)
    (e : U ≃ₜ EuclideanSpace ℝ (Fin (dim (strat x))) × ThomMather.OpenCone L),
    (∀ w : U, strat w = strat x ↔ (e w).2 = ThomMather.OpenCone.apex) ∧
      ∃ σ : Option κ → ι, Function.Injective σ ∧
        ∀ w : U, strat w = σ (ThomMather.OpenCone.strat SL.strat (e w).2)
  /-- A pseudomanifold is Hausdorff. -/
  t2Space : T2Space X := by infer_instance

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- `S ⊆ M` is a `C^n` submanifold of codimension `d` near `y`: some chart `e` of the `C^n`
maximal atlas at `y` flattens it, `e(S ∩ dom e) = im e ∩ F`, with `F` a subspace, `dim E/F = d`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-stratification. -/
def IsSubmanifoldAt (n : WithTop ℕ∞) (d : ℕ) (S : Set M) (y : M) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M, y ∈ e.source ∧ ∃ F : Submodule 𝕜 E,
    Module.rank 𝕜 (E ⧸ F) = d ∧ e '' (e.source ∩ S) = e.target ∩ F

/-- `S ⊆ M` is a `C^n` submanifold (of locally constant, possibly varying, codimension).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-stratification. -/
def IsSubmanifold (n : WithTop ℕ∞) (S : Set M) : Prop := ∀ y ∈ S, ∃ d, IsSubmanifoldAt 𝕜 E n d S y

variable {E} in
/-- The tangent plane of `S` at `y` read in the chart `e`: the span of the tangent cone of
`e(S ∩ dom e)` at `e y` (for a `C¹` submanifold the tangent cone is already `T_y S`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-condition. -/
def tangentPlaneIn (e : OpenPartialHomeomorph M E) (S : Set M) (y : M) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (tangentConeAt 𝕜 (e '' (e.source ∩ S)) (e y))

variable {𝕜 E} in
/-- The gap between subspaces: the Hausdorff distance of their closed unit balls. Planes
`τ_i → τ` in the Grassmannian iff `gap τ_i τ → 0`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-condition. -/
def Submodule.gap (V W : Submodule 𝕜 E) : ℝ :=
  Metric.hausdorffDist ((V : Set E) ∩ Metric.closedBall 0 1) ((W : Set E) ∩ Metric.closedBall 0 1)

/-- Whitney's condition (b) for the triple `(Y, X, x)`, read in the chart `e` at `x`. Let
`x_i ∈ X` and `y_i ∈ Y` both converge to `x`. Suppose the secant lines `e x_i e y_i` converge to
`ℓ` and the tangent planes `T_{y_i} Y` converge to a closed subspace `τ`. Then `ℓ ⊆ τ`. Limits
`τ` are taken closed because the gap does not see closures: in infinite dimension a dense proper
subspace has gap `0` to `E`. In finite dimension every subspace is closed.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-condition. -/
def WhitneyConditionAt (Y X : Set M) (x : M) : Prop :=
  ∀ (a b : ℕ → M) (ℓ τ : Submodule 𝕜 E), IsClosed (τ : Set E) →
    (∀ i, a i ∈ X ∩ (chartAt E x).source) →
    (∀ i, b i ∈ Y ∩ (chartAt E x).source) → Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 x) →
    Tendsto (fun i => (Submodule.span 𝕜 {chartAt E x (b i) - chartAt E x (a i)}).gap ℓ)
      atTop (𝓝 0) →
    Tendsto (fun i => (tangentPlaneIn 𝕜 (chartAt E x) Y (b i)).gap τ) atTop (𝓝 0) → ℓ ≤ τ

/-- Whitney's condition for the pair `(Y, X)`: the triple `(Y, X, x)` satisfies it for all `x ∈ X`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-condition. -/
def WhitneyCondition (Y X : Set M) : Prop := ∀ x ∈ X, WhitneyConditionAt 𝕜 E Y X x

/-- A `C^n` stratification of a manifold `M`: a stratification whose strata are `C^n` submanifolds.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-stratification. -/
structure CpStratification (n : WithTop ℕ∞) (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    (ι : Type v) extends Stratification M ι where
  isSubmanifold : ∀ α, IsSubmanifold 𝕜 E n (strat ⁻¹' {α})

/-- A `C^n` Whitney stratification, `1 ≤ n`: every pair of distinct strata satisfies Whitney's
condition. The bound `1 ≤ n` makes the strata `C¹` submanifolds, as Whitney's condition requires;
at `n = 0` strata are only topological submanifolds and `tangentPlaneIn` is not a tangent space.
See more: Mebkhout, Une autre équivalence de catégories, §1.1, unnumbered.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-stratification. -/
structure CpWhitneyStratification (n : WithTop ℕ∞) (M : Type u) [TopologicalSpace M]
    [ChartedSpace E M] (ι : Type v) extends CpStratification 𝕜 E n M ι where
  one_le : 1 ≤ n
  whitney : ∀ α β, α ≠ β → WhitneyCondition 𝕜 E (strat ⁻¹' {α}) (strat ⁻¹' {β})

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : Type*} [TopologicalSpace N]
  [ChartedSpace F N]

/-- `f` restricts to a `C^n` submersion `S → T`, `1 ≤ n`. First, `f(S) ⊆ T`. Second, `f` is
continuous on `S`. Third, at each `y ∈ S`, in the charts at `y` and `f y`, the local form `g` of
`f` is `C^n` on `s = e(S ∩ dom e ∩ f⁻¹ dom e')`, and its derivative within `s` maps `T_y S` onto
`T_{f y} T`. Continuity is needed, as in `ContMDiffWithinAt`: the chart at `f y` sees only
`f⁻¹ dom e'`, so the local forms alone allow `f` to jump between charts. The bound `1 ≤ n` makes
`g` differentiable within `s`, so `fderivWithin` is its derivative.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-stratification-map. -/
def IsSubmersionOn (n : WithTop ℕ∞) (f : M → N) (S : Set M) (T : Set N) : Prop :=
  1 ≤ n ∧ MapsTo f S T ∧ ContinuousOn f S ∧ ∀ y ∈ S,
    ContDiffOn 𝕜 n (chartAt F (f y) ∘ f ∘ (chartAt E y).symm)
      ((chartAt E y) '' ((chartAt E y).source ∩ S ∩ f ⁻¹' (chartAt F (f y)).source)) ∧
    tangentPlaneIn 𝕜 (chartAt F (f y)) T (f y) ≤
      (Submodule.span 𝕜 (tangentConeAt 𝕜 ((chartAt E y) '' ((chartAt E y).source ∩ S ∩
        f ⁻¹' (chartAt F (f y)).source)) (chartAt E y y))).map
        (fderivWithin 𝕜 (chartAt F (f y) ∘ f ∘ (chartAt E y).symm) ((chartAt E y) ''
          ((chartAt E y).source ∩ S ∩ f ⁻¹' (chartAt F (f y)).source)) (chartAt E y y) :
            E →ₗ[𝕜] F)

/-- A `C^n` Whitney stratification of `f : M → N`, `1 ≤ n` (carried by the two Whitney
stratifications): Whitney stratifications of `M` and `N` such that `f` maps each stratum of `M`
onto a stratum of `N` by a `C^n` submersion, in particular continuously (`IsSubmersionOn`). `M`,
`N` and the index types `ι`, `κ` may live in different universes.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.2.2, unnumbered.
Catalogue: rt-def-whitney-stratification-map. -/
structure WhitneyStratificationOfMap (n : WithTop ℕ∞) (f : M → N) (ι : Type v) (κ : Type*) where
  /-- The stratification of the source. -/
  source : CpWhitneyStratification 𝕜 E n M ι
  /-- The stratification of the target. -/
  target : CpWhitneyStratification 𝕜 F n N κ
  image_stratum : ∀ α, ∃ β, f '' (source.strat ⁻¹' {α}) = target.strat ⁻¹' {β} ∧
    IsSubmersionOn 𝕜 E F n f (source.strat ⁻¹' {α}) (target.strat ⁻¹' {β})

/-- `N` is transverse to `S`: at each `y ∈ N ∩ S`, `T_y N + T_y S = T_y M` (in the chart at `y`).
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.3, unnumbered (prose).
Catalogue: rt-def-normally-nonsingular-inclusion. -/
def IsTransverseTo (N S : Set M) : Prop :=
  ∀ y ∈ N ∩ S, tangentPlaneIn 𝕜 (chartAt E y) N y ⊔ tangentPlaneIn 𝕜 (chartAt E y) S y = ⊤
