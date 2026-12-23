/-
The Chern form of a line bundle on a complex scheme over a manifold of smooth points.
-/
import Canon.AlgebraicGeometry.Analytic.ComplexPoints
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Chern form of a line bundle

Let `X` be a scheme over `ℂ` and `j : M → X(ℂ)` the inclusion of an open set of smooth points, with
the smooth structure for which the regular functions are smooth.  A line bundle `N` on `X` gives a
holomorphic line bundle on `M`; for a Hermitian metric on it the Chern form is `i/2π` times the
curvature of the Chern connection.

## Main definitions

* `StatementNotions.IsComplexStructure I j J`: `J` is the complex structure of `M`.
* `StatementNotions.IsHermitianMetric I j N h`: `h` is a Hermitian metric on `N` over `M`.
* `StatementNotions.HasChernForm I j N w`: a Hermitian metric on `N` over `M` has Chern form `w`.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Over (Spec (CommRingCat.of ℂ))} (j : M → analyticPoints X)

/-- The points of `M` that `j` sends into the Zariski open set `W`. -/
def pointsOver (W : X.left.Opens) : Set M :=
  {x | ⊤ ≤ (j x).1 ⁻¹ᵁ W}

/-- The function on `M` given by a regular function `f` on a Zariski open set. -/
def regularFunction {W : X.left.Opens} (f : Γ(X.left, W)) (x : M) : ℂ :=
  evalOrZero f (j x)

/-- Through `j` the manifold `M` is an open set of smooth points of `X(ℂ)`, and `J` is its complex
structure: `j` is an open embedding, the regular functions are smooth on `M` with complex-linear
differentials for `J`, and these differentials separate tangent vectors. -/
def IsComplexStructure (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  Topology.IsOpenEmbedding j ∧
    (∀ {W : X.left.Opens} (f : Γ(X.left, W)),
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (regularFunction j f) (pointsOver j W) ∧ ∀ x ∈ pointsOver j W, ∀ v,
        mvfderiv I (regularFunction j f) x (J x v) =
          Complex.I * mvfderiv I (regularFunction j f) x v) ∧
    ∀ (x : M) (v : TangentSpace I x), (∀ {W : X.left.Opens} (f : Γ(X.left, W)),
      x ∈ pointsOver j W → mvfderiv I (regularFunction j f) x v = 0) → v = 0

/-- The functions `h s` are the squares `|s|²` of the lengths of local sections `s` of `N` for a
smooth Hermitian metric over `M`. -/
def IsHermitianMetric (N : X.left.Modules) (h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ) : Prop :=
  (∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(N, W)) (f : Γ(X.left, W')), ∀ x ∈ pointsOver j W',
    h (f • N.res hW s) x = ‖regularFunction j f x‖ ^ 2 * h s x) ∧
  ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s →
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h s) (pointsOver j W) ∧ ∀ x ∈ pointsOver j W, 0 < h s x

/-- Over the open set `M` of smooth points of `X(ℂ)`, embedded by `j`, the line bundle `N` has a
smooth Hermitian metric with *Chern form* `w`: for every local generator `s` of `N` the form `w` is
`-(i/2π) ∂∂̄ log |s|²`, that is, `i/2π` times the curvature of the Chern connection.

See more: standard notion (first Chern form of a Hermitian holomorphic line bundle)
Convention: for the Fubini–Study metric on `𝒪(1)` it is positive, with integral one over a line. -/
def HasChernForm [IsManifold I ∞ M] (N : X.left.Modules)
    (w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  N.IsInvertible ∧ ∃ J, IsComplexStructure I j J ∧
    ∃ h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ, IsHermitianMetric I j N h ∧
      ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → ∀ x ∈ pointsOver j W,
        w x = (4 * Real.pi)⁻¹ • Manifold.extDeriv I (fun y =>
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)
            ((mvfderiv I (fun z => Real.log (h s z)) y).comp (J y))) x

end StatementNotions
