import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Support

/-!
# The Chern–Simons functional of connections on a trivial bundle

A connection on the trivial `SU(n)`-bundle over a manifold is a one-form with values in skew
Hermitian traceless matrices. Its Chern–Simons three-form is integrated with a partition of unity
subordinate to positively oriented parametrisations, the result being independent of both choices
(`Canon.IsChernSimonsInvariant.unique`); for flat connections the value modulo `1` is the
Chern–Simons invariant.

## Main definitions

* `Canon.IsSUConnection`: an `𝔰𝔲(n)`-valued smooth one-form;
* `Canon.IsFlatConnection`: a smooth one-form with vanishing curvature;
* `Canon.chernSimonsDensity`: the coefficient of the Chern–Simons three-form;
* `Canon.IsPositiveParametrisation`: coordinates on an open part of an oriented three-manifold;
* `Canon.IsChernSimonsInvariant`: the invariant of a connection on an oriented three-manifold.
-/

noncomputable section

open Module Set MeasureTheory
open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A matrix-valued one-form on a manifold: a real-linear map on each tangent space. -/
abbrev MatrixOneForm (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] (n : ℕ) : Type :=
  ∀ x : M, TangentSpace I x →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pullback of a matrix-valued one-form along a map from a vector space, as a function of
the point and the vector. -/
def MatrixOneForm.pullback (A : MatrixOneForm I M n) (g : V → M) (y v : V) :
    Matrix (Fin n) (Fin n) ℂ :=
  A (g y) (mfderiv 𝓘(ℝ, V) I g y v)

/-- The derivative at `y` in the direction `u` of the value on a constant vector `v` of a
matrix-valued one-form on a vector space, taken entry by entry. -/
def directionalDerivative (a : V → V → Matrix (Fin n) (Fin n) ℂ) (y u v : V) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ a z v i j) y u

/-- The curvature `da + a ∧ a` of a matrix-valued one-form on a vector space, evaluated on two
constant vectors. -/
def curvature (a : V → V → Matrix (Fin n) (Fin n) ℂ) (y u v : V) : Matrix (Fin n) (Fin n) ℂ :=
  directionalDerivative a y u v - directionalDerivative a y v u + (a y u * a y v - a y v * a y u)

/-- A matrix-valued one-form is smooth when its entries are smooth in every preferred chart. -/
def MatrixOneForm.IsSmooth (A : MatrixOneForm I M n) : Prop :=
  ∀ (x : M) (v : E) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun y ↦ A.pullback (extChartAt I x).symm y v i j) (extChartAt I x).target

/-- An `SU(n)`-connection on the trivial bundle over a manifold: a smooth one-form whose values
are skew-Hermitian matrices of trace zero.


-/
structure IsSUConnection [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (A : MatrixOneForm I M n) : Prop where
  /-- The values are skew-Hermitian. -/
  conjTranspose_eq_neg : ∀ x v, (A x v).conjTranspose = -A x v
  /-- The values have trace zero. -/
  trace_eq_zero : ∀ x v, Matrix.trace (A x v) = 0
  /-- The entries are smooth in charts. -/
  contDiffOn : A.IsSmooth

/-- A connection on the trivial bundle of a matrix group is flat when it is smooth and its
curvature `dA + ½ [A ∧ A] = dA + A ∧ A` vanishes in every preferred chart.


-/
def IsFlatConnection [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (A : MatrixOneForm I M n) : Prop :=
  A.IsSmooth ∧ ∀ (x : M), ∀ y ∈ (extChartAt I x).target, ∀ u v : E,
    curvature (A.pullback (extChartAt I x).symm) y u v = 0

/-- The coordinate vector `eᵢ` of `ℝ³`. -/
abbrev coordinateVector (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The coefficient of `dt₁ ∧ dt₂ ∧ dt₃` in the Chern–Simons form `tr (a ∧ da + ⅔ a ∧ a ∧ a)` of
a matrix-valued one-form `a` on `ℝ³`.


-/
def chernSimonsDensity (a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (t : Fin 3 → ℝ) : ℝ :=
  ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    (Matrix.trace
      (a t (coordinateVector (π 0)) *
          directionalDerivative a t (coordinateVector (π 1)) (coordinateVector (π 2)) +
        (2 / 3 : ℂ) • (a t (coordinateVector (π 0)) * a t (coordinateVector (π 1)) *
          a t (coordinateVector (π 2))))).re

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- `g` parametrises an open part of an oriented three-manifold by the open set `U ⊆ ℝ³`,
positively: it is smooth and injective there and sends the coordinate vectors to positive frames.


-/
structure IsPositiveParametrisation (o : ManifoldOrientation I M) (U : Set (Fin 3 → ℝ))
    (g : (Fin 3 → ℝ) → M) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- Different parameters give different points. -/
  injOn : U.InjOn g
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ g U
  /-- The coordinate vectors go to a positive frame. -/
  isPositiveFrame : ∀ t ∈ U, ∃ h : finrank ℝ E = 3,
    IsPositiveFrame (o.orient (g t))
      fun k ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t (coordinateVector (Fin.cast h k))

/-- The integral over `U` of the Chern–Simons form of `A` in the coordinates `g`, weighted by `r`
and divided by `8π²`. -/
def chernSimonsIntegral (A : MatrixOneForm I M n) (U : Set (Fin 3 → ℝ)) (g : (Fin 3 → ℝ) → M)
    (r : M → ℝ) : ℝ :=
  (1 / (8 * Real.pi ^ 2)) * ∫ t in U, r (g t) * chernSimonsDensity (A.pullback g) t

/-- `S` is the Chern–Simons invariant of the connection `A` on the trivial bundle over an oriented
three-manifold, for `SU(n)` with `2 ≤ n`: `(1 / 8π²) ∫ tr (A ∧ dA + ⅔ A ∧ A ∧ A)`, the integral
being computed in finitely many positive parametrisations with a partition of unity subordinate to
them.


-/
def IsChernSimonsInvariant [BoundarylessManifold I M] (o : ManifoldOrientation I M)
    (A : MatrixOneForm I M n) (S : ℝ) : Prop :=
  2 ≤ n ∧ IsSUConnection A ∧
    ∃ (m : ℕ) (U : Fin m → Set (Fin 3 → ℝ)) (g : Fin m → (Fin 3 → ℝ) → M) (ρ : Fin m → C(M, ℝ)),
      (∀ i, IsPositiveParametrisation o (U i) (g i)) ∧
        (∀ i, HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ g i '' U i) ∧
        (∀ x, ∑ i, ρ i x = 1) ∧
        S = ∑ i, chernSimonsIntegral A (U i) (g i) (ρ i)

end Canon

end
