import Canon.Gauge.Connection
import Canon.Lemmas.Links2.ConnectionForm.Basic
import Canon.Lemmas.Links2.ConnectionForm.Trivial
import Canon.Published2.ConnectionForm

/-!
# Tests for connection forms

* The connection form of `d + A` on a trivial bundle is `A`.
* There is at most one connection form on the base set of a trivialization and, for a fibre of
  finite dimension, exactly one. It is given by the covariant derivatives of the vectors of a frame.
* The change of the trivialization is a gauge transformation: with the transition function `g` the
  forms satisfy `g ω = dg + ω' g`.
* The form of a connection on the trivial bundle of a matrix group, in the sense of
  `Gauge.Connection`, is the connection form of its covariant derivative.
-/

namespace Published2.ConnectionFormSanity

open Bundle
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The connection form of `d + A` on a trivial bundle is `A`. -/
theorem isConnectionForm_trivial (e : Trivialization F (π F (Bundle.Trivial M F))) [MemTrivializationAtlas e]
    (A : (x : M) → TangentSpace I x →L[𝕜] F →L[𝕜] F) :
    IsConnectionForm (trivialCovariantDerivative A) e A := by
  have he := Bundle.Trivial.eq_trivialization M F e
  subst he
  intro x _ s _ v
  simp only [Bundle.Trivial.linearMapAt_trivialization]
  rfl

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V) (e e' : Trivialization F (π F V))
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']

/-- On the base set of a trivialization there is at most one connection form. -/
theorem isConnectionForm_unique (ω ω' : (x : M) → TangentSpace I x →L[𝕜] F →L[𝕜] F)
    (h : IsConnectionForm cov e ω) (h' : IsConnectionForm cov e ω') : ∀ x ∈ e.baseSet, ω x = ω' x :=
  fun _ hx ↦ h.eqOn h' hx

/-- A covariant derivative on a bundle of finite rank has a connection form in every
trivialization. -/
theorem exists_isConnectionForm [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] : ∃ ω, IsConnectionForm cov e ω :=
  Published2.exists_isConnectionForm cov e

variable {cov e e'} {ω ω' : (x : M) → TangentSpace I x →L[𝕜] F →L[𝕜] F}

/-- In a basis `b` of the fibre the coefficients of the connection form are those of the covariant
derivatives of the frame: `∇_v b j = ∑ i, ω i j (v) b i`. -/
theorem isConnectionForm_iff_frame [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 F) : IsConnectionForm cov e ω ↔ ∀ x ∈ e.baseSet, ∀ (v : TangentSpace I x) (j : ι),
      cov (fun y ↦ e.symm y (b j)) x v = ∑ i, b.repr (ω x v (b j)) i • e.symm x (b i) := by
  have h1 {x : M} (hx : x ∈ e.baseSet) (f : F) : e.symm x f = ∑ i, b.repr f i • e.symm x (b i) := by
    simp only [← e.symmL_apply (R := 𝕜) hx, ← map_smul, ← map_sum, b.sum_repr]
  refine ⟨fun h x hx v j ↦ (h.apply_symm hx v (b j)).trans (h1 hx _), fun h ↦ ?_⟩
  obtain ⟨ω₀, h₀⟩ := Published2.exists_isConnectionForm cov e
  refine isConnectionForm_iff_symm.2 fun x hx v f ↦ ?_
  have h2 : (ω x v : F →ₗ[𝕜] F) = ω₀ x v := b.ext fun j ↦ by
    have h3 := (h₀.apply_symm hx v (b j)).symm.trans ((h x hx v j).trans (h1 hx _).symm)
    simpa [e.linearMapAt_symm hx] using congrArg (e.linearMapAt 𝕜 x) h3.symm
  exact (h₀.apply_symm hx v f).trans (congrArg (e.symm x) (LinearMap.congr_fun h2 f).symm)

/-- The connection forms in two trivializations differ by the gauge transformation of the transition
function `g`: `g ω = dg + ω' g`. -/
theorem isConnectionForm_coordChange (h : IsConnectionForm cov e ω) (h' : IsConnectionForm cov e' ω') {x : M}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (v : TangentSpace I x) (f : F) :
    e.coordChangeL 𝕜 e' x (ω x v f) =
      mvfderiv I (fun y ↦ e.coordChangeL 𝕜 e' y f) x v + ω' x v (e.coordChangeL 𝕜 e' x f) :=
  h.coordChange h' hx hx' v f

open scoped ContDiff in
/-- Let `A` be a connection on the trivial bundle of a group of matrices. Its covariant derivative
`∇_v σ = dσ(v) + A(v) σ` on the functions with values in the matrices has the connection form
`A`. -/
theorem isConnectionForm_gauge {E H M 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (A : Gauge.Connection I M G)
    (cov : CovariantDerivative I 𝔸 (Bundle.Trivial M 𝔸))
    (hcov : ∀ (σ : M → 𝔸) (x : M) (v : TangentSpace I x), cov σ x v = mvfderiv I σ x v + A x ![v] * σ x)
    (e : Trivialization 𝔸 (π 𝔸 (Bundle.Trivial M 𝔸))) [MemTrivializationAtlas e]
    (θ : (x : M) → TangentSpace I x →L[ℝ] 𝔸 →L[ℝ] 𝔸) :
    IsConnectionForm cov e θ ↔ ∀ x v X, θ x v X = A x ![v] * X := by
  have he := Bundle.Trivial.eq_trivialization M 𝔸 e
  subst he
  simp only [IsConnectionForm, Bundle.Trivial.linearMapAt_trivialization]
  refine ⟨fun h x v X ↦ ?_, fun h x _ s _ v ↦ (hcov s x v).trans ?_⟩
  · have h1 := h x trivial (fun _ ↦ X) (mdifferentiableAt_trivial_section.2 mdifferentiableAt_const) v
    exact add_left_cancel (h1.symm.trans (hcov _ x v))
  · rw [← h]
    rfl

end Published2.ConnectionFormSanity
