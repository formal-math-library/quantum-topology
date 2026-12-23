import Canon.Other.Proofs.Manifold.GaugeTransformation
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Spectral flow of connections on an oriented Riemannian three-manifold

For a connection `A` the operator `(a, f) ↦ (⋆ d_A a - d_A f, ⋆ d_A ⋆ a)` acts on pairs of an
`𝔰𝔲(n)`-valued one-form and function, a three-form being read as the function `⋆` of it. Along a
path of connections its eigenvalues that cross zero are counted with signs, by a subdivision of
the path with levels that avoid the spectrum on each piece.

## Main definitions

* `Canon.IsSignatureOperatorValue`: the operator, in positive parametrisations;
* `Canon.InSignatureEigenspace`, `Canon.spectralSpan`: its eigenspaces;
* `Canon.IsConnectionPath`: smooth paths of connections;
* `Canon.IsSpectralSubdivision`, `Canon.IsSpectralFlow`: the spectral flow of a path.
-/

noncomputable section

open Matrix Module Set
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ}

/-- The vector density `√G G⁻¹ w` of a matrix-valued covector `w` for the metric matrix `G`. -/
def weightedDual (G : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (i : Fin 3) :
    Matrix (Fin n) (Fin n) ℂ :=
  Real.sqrt G.det • ∑ j, G⁻¹ i j • w j

/-- The component `l` of `⋆ d_A a` in coordinates with metric matrix `G`: the index of
`(d_A a)₁₂, (d_A a)₂₀, (d_A a)₀₁` is lowered by `G` and divided by `√G`. -/
def twistedCurl (G : Matrix (Fin 3) (Fin 3) ℝ)
    (A a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (t : Fin 3 → ℝ) (l : Fin 3) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt G.det)⁻¹ •
    ∑ m, G l m • twistedDifferential A a t (coordinateVector (m + 1)) (coordinateVector (m + 2))

/-- The function `⋆ d_A ⋆ a`, that is the covariant divergence of `a`, in coordinates with metric
matrices `G`. -/
def twistedDivergence (G : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (A a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (t : Fin 3 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt (G t).det)⁻¹ • ∑ i,
    (directionalDerivative (fun z _ ↦ weightedDual (G z) (fun j ↦ a z (coordinateVector j)) i) t
        (coordinateVector i) 0 +
      (A t (coordinateVector i) * weightedDual (G t) (fun j ↦ a t (coordinateVector j)) i -
        weightedDual (G t) (fun j ↦ a t (coordinateVector j)) i * A t (coordinateVector i)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The matrix of a Riemannian metric in a parametrisation. -/
def metricMatrix (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M ↦ TangentSpace I x)
    (φ : (Fin 3 → ℝ) → M) (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ g.inner (φ t) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I φ t (coordinateVector i))
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I φ t (coordinateVector j))

/-- `(b, h)` is the image of `(a, f)` under the operator
`(a, f) ↦ (⋆ d_A a - d_A f, ⋆ d_A ⋆ a)` of a connection `A` on an oriented Riemannian
three-manifold.


-/
def IsSignatureOperatorValue [BoundarylessManifold I M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M ↦ TangentSpace I x)
    (o : ManifoldOrientation I M) (A a : MatrixOneForm I M n) (f : M → Matrix (Fin n) (Fin n) ℂ)
    (b : MatrixOneForm I M n) (h : M → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (U : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → M), IsPositiveParametrisation o U φ → ∀ t ∈ U,
    (∀ l, b.pullback φ t (coordinateVector l) =
      twistedCurl (metricMatrix g φ t) (A.pullback φ) (a.pullback φ) t l -
        (covariantDifferential A f).pullback φ t (coordinateVector l)) ∧
    h (φ t) = twistedDivergence (metricMatrix g φ) (A.pullback φ) (a.pullback φ) t

/-- `p = (a, f)` lies in the eigenspace of `μ` for the operator of `A` on smooth `𝔰𝔲(n)`-valued
one-forms and functions: the operator takes it to `μ p`. The non-zero such pairs are the
eigenvectors with eigenvalue `μ`.


-/
def InSignatureEigenspace (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M ↦ TangentSpace I x)
    (o : ManifoldOrientation I M) (A : MatrixOneForm I M n) (μ : ℝ)
    (p : MatrixOneForm I M n × (M → Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  IsSUConnection p.1 ∧ IsSUSection I p.2 ∧
    IsSignatureOperatorValue g o A p.1 p.2 (μ • p.1) (μ • p.2)

/-- The sum of the eigenspaces of the operator of `A` whose eigenvalues lie in `s`: its
dimension is the number of these eigenvalues, with multiplicity.


-/
def spectralSpan (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M ↦ TangentSpace I x)
    (o : ManifoldOrientation I M) (A : MatrixOneForm I M n) (s : Set ℝ) :
    Submodule ℝ (MatrixOneForm I M n × (M → Matrix (Fin n) (Fin n) ℂ)) :=
  Submodule.span ℝ {p | ∃ μ ∈ s, InSignatureEigenspace g o A μ p}

/-- A smooth path of `SU(n)`-connections, parametrised by the unit interval.


-/
structure IsConnectionPath [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (P : ℝ → MatrixOneForm I M n) : Prop where
  /-- Every member is a connection. -/
  isSUConnection : ∀ s ∈ Icc (0 : ℝ) 1, IsSUConnection (P s)
  /-- The entries are smooth in the parameter and the point together. -/
  contDiffOn : ∀ (x : M) (v : E) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (P p.1).pullback (extChartAt I x).symm p.2 v i j)
      (Icc 0 1 ×ˢ (extChartAt I x).target)

/-- A subdivision `0 = t 0 ≤ … ≤ t N = 1` of a path with levels `c 0, …, c (N + 1)`: the level
`c (i + 1)` is no eigenvalue between `t i` and `t (i + 1)`; at the start `c 0` is negative with no
eigenvalue in `[c 0, 0)` and at the end `c (N + 1)` is negative with none in `[c (N + 1), 0)`; and
`k i` is the number of eigenvalues between `c i` and `c (i + 1)` at `t i`.


-/
structure IsSpectralSubdivision
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M ↦ TangentSpace I x)
    (o : ManifoldOrientation I M) (P : ℝ → MatrixOneForm I M n) (N : ℕ) (t c : ℕ → ℝ)
    (k : ℕ → ℕ) : Prop where
  /-- The subdivision starts at `0`. -/
  start_eq : t 0 = 0
  /-- The subdivision ends at `1`. -/
  end_eq : t N = 1
  /-- The points increase. -/
  monotone : ∀ i < N, t i ≤ t (i + 1)
  /-- The first level is negative. -/
  start_neg : c 0 < 0
  /-- The last level is negative. -/
  end_neg : c (N + 1) < 0
  /-- No eigenvalue at the start lies in `[c 0, 0)`. -/
  start_gap : spectralSpan g o (P 0) (Ico (c 0) 0) = ⊥
  /-- No eigenvalue at the end lies in `[c (N + 1), 0)`. -/
  end_gap : spectralSpan g o (P 1) (Ico (c (N + 1)) 0) = ⊥
  /-- The levels avoid the spectrum on their pieces. -/
  avoids : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), spectralSpan g o (P s) {c (i + 1)} = ⊥
  /-- The numbers count the eigenvalues between consecutive levels. -/
  rank_eq : ∀ i ≤ N,
    Module.rank ℝ (spectralSpan g o (P (t i)) (uIoo (c i) (c (i + 1)))) = (k i : Cardinal)

/-- The number of upward minus downward crossings that a subdivision counts: passing to a higher
level loses the eigenvalues between the levels, passing to a lower one gains them. -/
def crossingNumber (N : ℕ) (c : ℕ → ℝ) (k : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N + 1), (if c (i + 1) < c i then 1 else -1) * (k i : ℤ)

/-- `F` is the spectral flow of the operators of a path of connections: the number of eigenvalues
that cross zero upwards minus those crossing downwards, as counted by a subdivision with levels.


-/
def IsSpectralFlow [CompactSpace M] [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M ↦ TangentSpace I x)
    (o : ManifoldOrientation I M) (P : ℝ → MatrixOneForm I M n) (F : ℤ) : Prop :=
  IsConnectionPath P ∧ ∃ δ : ℝ,
    (∃ N t c k, IsSpectralSubdivision g o P N t c k ∧ ∀ i, c i ∈ Metric.closedBall 0 δ) ∧
      ∀ N t c k, IsSpectralSubdivision g o P N t c k → (∀ i, c i ∈ Metric.closedBall 0 δ) →
        crossingNumber N c k = F

end Canon

end
