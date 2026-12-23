import Canon.Other.Proofs.Manifold.ChernSimons
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Gauge transformations and the twisted de Rham complex in low degrees

A gauge transformation of the trivial `SU(n)`-bundle is a smooth map to `SU(n)`; it acts on
connections by `g · A = g⁻¹ A g + g⁻¹ dg`. A connection `A` differentiates `𝔰𝔲(n)`-valued
functions by `d_A f = df + [A, f]` and one-forms by `d_A a = da + [A, a]`, and a flat connection
gives a complex in this way.

## Main definitions

* `Canon.IsGaugeTransformation`, `Canon.gaugeTransform`, `Canon.IsGaugeEquivalent`;
* `Canon.IsSUSection`, `Canon.covariantDifferential`, `Canon.IsCovariantlyClosed`;
* `Canon.IsIrreducibleConnection`, `Canon.HasVanishingFirstCohomology`.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

variable (I) in
/-- The differential of a matrix-valued function at a point, taken entry by entry. -/
def matrixDifferential
    (f : M → Matrix (Fin n) (Fin n) ℂ) (x : M) :
    TangentSpace I x →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun v := Matrix.of fun i j ↦ mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ f y i j) x v
  map_add' u v := Matrix.ext fun i j ↦ map_add (mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ f y i j) x) u v
  map_smul' c v := Matrix.ext fun i j ↦ map_smul (mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ f y i j) x) c v

variable (I) in
/-- A gauge transformation of the trivial `SU(n)`-bundle: a smooth map to `SU(n)`.


-/
structure IsGaugeTransformation [IsManifold I ∞ M]
    (g : M → Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- The values are special unitary. -/
  mem : ∀ x, g x ∈ specialUnitaryGroup (Fin n) ℂ
  /-- The entries are smooth. -/
  smooth : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ g x i j

/-- The connection `g · A = g⁻¹ A g + g⁻¹ dg`.


-/
def gaugeTransform (g : M → Matrix (Fin n) (Fin n) ℂ) (A : MatrixOneForm I M n) :
    MatrixOneForm I M n := fun x ↦
  LinearMap.mulLeft ℝ (g x)ᴴ ∘ₗ (LinearMap.mulRight ℝ (g x) ∘ₗ A x + matrixDifferential I g x)

/-- Two connections on the trivial `SU(n)`-bundle are gauge equivalent when a gauge transformation
carries one to the other.


-/
def IsGaugeEquivalent [IsManifold I ∞ M] (A B : MatrixOneForm I M n) : Prop :=
  ∃ g, IsGaugeTransformation I g ∧ gaugeTransform g A = B

variable (I) in
/-- A smooth function with values in the skew-Hermitian matrices of trace zero, that is a section
of the trivial bundle with fibre `𝔰𝔲(n)`.


-/
structure IsSUSection [IsManifold I ∞ M]
    (f : M → Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- The values are skew-Hermitian. -/
  conjTranspose_eq_neg : ∀ x, (f x)ᴴ = -f x
  /-- The values have trace zero. -/
  trace_eq_zero : ∀ x, Matrix.trace (f x) = 0
  /-- The entries are smooth. -/
  smooth : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f x i j

/-- The covariant differential `d_A f = df + [A, f]` of a matrix-valued function, that is of a
section of the endomorphism bundle of the trivial bundle with connection `A`. It is meant for
smooth functions; an entry that is not differentiable has derivative zero by default. -/
def covariantDifferential (A : MatrixOneForm I M n) (f : M → Matrix (Fin n) (Fin n) ℂ) :
    MatrixOneForm I M n := fun x ↦
  matrixDifferential I f x + LinearMap.mulRight ℝ (f x) ∘ₗ A x -
    LinearMap.mulLeft ℝ (f x) ∘ₗ A x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two-form `d_A a = da + [A, a]` of matrix-valued one-forms on a vector space, evaluated on
two constant vectors. -/
def twistedDifferential (A a : V → V → Matrix (Fin n) (Fin n) ℂ) (y u v : V) :
    Matrix (Fin n) (Fin n) ℂ :=
  directionalDerivative a y u v - directionalDerivative a y v u +
    (A y u * a y v - a y v * A y u) - (A y v * a y u - a y u * A y v)

/-- A smooth one-form is closed for a smooth connection `A` when `d_A a = da + [A, a]` vanishes in
every preferred chart.


-/
def IsCovariantlyClosed [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (A a : MatrixOneForm I M n) : Prop :=
  A.IsSmooth ∧ a.IsSmooth ∧ ∀ (x : M), ∀ y ∈ (extChartAt I x).target, ∀ u v : E,
    twistedDifferential (A.pullback (extChartAt I x).symm) (a.pullback (extChartAt I x).symm)
      y u v = 0

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- An `SU(n)`-connection is irreducible when no `𝔰𝔲(n)`-valued function other than zero is
covariantly constant, that is when `H⁰(M, d_A)` vanishes.


-/
def IsIrreducibleConnection (A : MatrixOneForm I M n) : Prop :=
  IsSUConnection A ∧ ∀ f, IsSUSection I f → covariantDifferential A f = 0 → f = 0

/-- The first cohomology `H¹(M, d_A)` of a flat `SU(n)`-connection vanishes: every closed
`𝔰𝔲(n)`-valued one-form is the covariant differential of a function.


-/
def HasVanishingFirstCohomology (A : MatrixOneForm I M n) : Prop :=
  IsSUConnection A ∧ IsFlatConnection A ∧ ∀ a, IsSUConnection a → IsCovariantlyClosed A a →
    ∃ f, IsSUSection I f ∧ covariantDifferential A f = a

end Canon

end
