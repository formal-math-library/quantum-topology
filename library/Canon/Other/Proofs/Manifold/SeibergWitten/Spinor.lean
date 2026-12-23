import Canon.Other.Proofs.Manifold.Frame
import Canon.Other.Proofs.Manifold.SmoothNonsingularField
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The spinor bundle of a nonsingular vector field

In a positive frame Clifford multiplication by `eⱼ` is `-i σⱼ` on `ℂ²`, and the coefficient vector
`v` of the unit vector along a field `u` gives the line of `v · σ` with eigenvalue one. The spinor
bundle of the spin^c structure of `u` is `ℂ²` tensored with the dual of this line. Its sections
are the matrix functions `Ψ` with `Ψ P = Ψ`, `P` the projection to the line. A connection on its
determinant line is the one induced by the projection plus an imaginary one-form `i a`.

## Main definitions

* `Canon.SeibergWitten.pauli`, `clifford`, `pauliVector`;
* `Canon.SeibergWitten.unitCoord`, `lineProjection`, `IsSpinor`;
* `Canon.SeibergWitten.spinorDeriv`, `dirac`, `referenceCurvature`, `quadratic`.
-/

noncomputable section

open Matrix Complex
open scoped Manifold ContDiff

namespace Canon.SeibergWitten

/-- The three Pauli matrices.
-/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- Clifford multiplication on `ℂ²` by the `j`-th vector of a positive orthonormal frame.
-/
def clifford (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-I) • pauli j

/-- The Hermitian matrix `b · σ`, which is Clifford multiplication by the imaginary covector with
coefficients `i b`.
-/
def pauliVector (b : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, (b j : ℂ) • pauli j

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  (e : PositiveFrame o) (u : SmoothNonsingularField 3 M)

/-- The unit vector along `u` in the metric of the frame, in coefficients. -/
def unitCoord (x : M) : Fin 3 → ℝ :=
  (Real.sqrt (∑ i, e.coord x (u x) i ^ 2))⁻¹ • e.coord x (u x)

/-- The projection `(1 + v · σ) / 2` of `ℂ²` to the eigenline of eigenvalue one of the unit
vector `v` along `u`. -/
def lineProjection (x : M) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + pauliVector (unitCoord e u x))

/-- A spinor field of the spin^c structure of the nonsingular vector field `u`, written in the
frame: at each point a linear map of `ℂ²` vanishing on the line orthogonal to the distinguished
eigenline, that is, an element of `ℂ²` tensored with the dual of the eigenline.

-/
def IsSpinor (Ψ : M → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x, Ψ x * lineProjection e u x = Ψ x

/-- The derivative of a matrix function along the `k`-th vector of the frame, entry by entry. -/
def entryDeriv (Ψ : M → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s => e.deriv (fun y => Ψ y r s) k x

/-- The Levi-Civita connection on `ℂ²` in the frame, along the `k`-th vector. -/
def spinConnection (k : Fin 3) (x : M) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ i, ∑ j, (e.connectionCoeff k i j x : ℂ) • (clifford i * clifford j)

/-- The covariant derivative of a spinor along the `k`-th vector of the frame, for the connection
`A` on the determinant line which differs from the projected one by the imaginary one-form with
coefficients `i a`; the latter enters with the factor one half.

-/
def spinorDeriv (a : M → Fin 3 → ℝ) (Ψ : M → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  entryDeriv e Ψ k x * lineProjection e u x + spinConnection e k x * Ψ x +
    (I * a x k / 2) • Ψ x

/-- The Dirac operator of the connection given by `a`.

-/
def dirac (a : M → Fin 3 → ℝ) (Ψ : M → Matrix (Fin 2) (Fin 2) ℂ) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, clifford k * spinorDeriv e u a Ψ k x

/-- The curvature of the projected connection on the determinant line of the spinor bundle, as
the real form `F` such that the curvature is `i F`: minus the area form of the sphere pulled back
by the unit vector along `u`.

-/
def referenceCurvature : TwoForm M := fun x =>
  -((Matrix.detRowAlternating (R := ℝ) (n := Fin 3)).curryLeft (unitCoord e u x)).compLinearMap
    (mvfderiv (𝓡 3) (unitCoord e u) x).toLinearMap

/-- The imaginary part of the quadratic map `q(ψ, φ)` in the coframe, half the real part of
`⟨σⱼ ψ, φ⟩`; on the diagonal it is half the Bloch vector of `ψ`.

-/
def quadratic (ψ φ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) : ℝ :=
  ((φ.conjTranspose * pauli j * ψ).trace).re / 2

end Canon.SeibergWitten
