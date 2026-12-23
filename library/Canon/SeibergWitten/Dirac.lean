/-
The spinor connection, the Dirac operator and the curvature of the gauge field on a
three-manifold with a frame and a nowhere vanishing vector field.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Canon.Manifold.FrameCalculus
import Canon.SeibergWitten.Spinor

/-!
# The Dirac operator of a frame and a vector field

Let `M` be a three-manifold with a global frame `e` of vector fields, `he` the fact that it is
a frame, `g` the metric for which it is orthonormal, and `u` a nowhere vanishing vector field.
The frame trivialises the bundle of spinors: spinors are functions `ψ : M → ℍ[ℝ]`, Clifford
multiplication by `e i` is left multiplication by the `i`-th imaginary unit, and the complex
structure at `x` is the one of the unit vector `direction he u x` (`SeibergWitten.spinorSMul`).
This is the spin-c structure of the field `u`.  Gauge fields are the connections
`A₀ + i a` on the determinant line bundle, where `A₀` is the base connection coming from the
frame and `u`, and `a` is a real one-form, given by its components `a i = a (e i)`.

The operators are written pointwise: at a point `x` they take the value of the one-form `a`, the
value of the spinor and the derivatives `dψ i = e i ψ` of the spinor along the frame.

## Main definitions

* `SeibergWitten.spinorDeriv he u x a ψ dψ i`: the covariant derivative `∇^A_{e i} ψ`.
* `SeibergWitten.dirac he u x a ψ dψ`: the Dirac operator `D_A ψ`.
* `SeibergWitten.curvature he u x a da i j`: the curvature `F_A (e i, e j)` divided by `i`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of the vector field `u` at `x`, in the frame `e`: the coordinates of `u x` in
the basis `e 0 x, e 1 x, e 2 x`, divided by their Euclidean norm.  It is the unit vector
`u / |u|` for the metric making the frame orthonormal, and is `0` where `u` vanishes. -/
def direction (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    Fin 3 → ℝ :=
  (Real.sqrt (∑ j, he.coeff j x (u x) ^ 2))⁻¹ • fun i => he.coeff i x (u x)

/-- The spin connection of the frame in the direction `e i`, as an imaginary quaternion: with
`ω j k = g (∇_{e i} e j, e k)` the Levi-Civita coefficients of the frame, it is
`ω 1 2 • i + ω 2 0 • j + ω 0 1 • k` (indices from `0`), which is the sum over `j < k` of
`ω j k` times the product of the imaginary units of `e j` and `e k`. -/
def spinCoeff (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) (x : M) : ℍ[ℝ] :=
  ⟨0, frameLeviCivitaCoeff he i 1 2 x, frameLeviCivitaCoeff he i 2 0 x,
    frameLeviCivitaCoeff he i 0 1 x⟩

/-- The covariant derivative `∇^A_{e i} ψ` at `x` of a spinor, for the Clifford connection of the
gauge field `A = A₀ + i a`.  It is the sum of the derivative `dψ i` of `ψ` along `e i`, of the
term `(1/2) Γ_i ψ` of the Levi-Civita connection (`SeibergWitten.spinCoeff`, acting on the left,
that is `(1/2) ∑_{j<k} g (∇_{e i} e j, e k) c(e j) c(e k) ψ`), of the term
`-(1/2) ψ (e i n) n` which makes the complex structure of the unit vector field
`n = direction he u` parallel, and of `(1/2) (i a i) ψ`, which in the quaternions is
`-(a i / 2) ψ n`.  The first three terms are the connection of the base gauge field `A₀`.
Where `u` vanishes its direction is `0`, and a derivative of the direction that does not exist
is `0`. -/
def spinorDeriv (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) : ℍ[ℝ] :=
  dψ i + (1 / 2 : ℝ) • (spinCoeff he i x * ψ)
    - (1 / 2 : ℝ) •
      (ψ * frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x))
    - (a i / 2) • (ψ * imQ (direction he u x))

/-- The spin-c Dirac operator `D_A ψ` at `x`, for the gauge field `A = A₀ + i a`: Clifford
multiplication applied to the covariant derivative, `∑ i, c(e i) ∇^A_{e i} ψ`, where `e` is the
orthonormal frame.  The arguments are the value `a` of the one-form, the value `ψ` of the spinor
and its derivatives `dψ` along the frame, all at `x`; Clifford multiplication `c(e i)` is left
multiplication by the `i`-th imaginary unit. -/
def dirac (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ i, clifford (Pi.single i 1) (spinorDeriv he u x a ψ dψ i)

/-- The curvature of the gauge field `A = A₀ + i a` at `x`, evaluated on the frame fields
`e i, e j` and divided by `i`: the curvature two-form `F_A` is imaginary valued and
`F_A (e i, e j) = i • curvature he u x a da i j`.  Here `a` is the value of the one-form,
`da i j` is the derivative along `e i` of its component `a j`, so that the first three terms are
the exterior derivative `(d a) (e i, e j) = e i (a j) - e j (a i) - a ([e i, e j])`; the last
term is the curvature of the base connection `A₀`, namely minus the triple product
`n · (e i n × e j n)` for the unit vector field `n = direction he u`, the pull-back by `n` of
minus the area form of the unit sphere.  Where `u` vanishes its direction is `0`, and a
derivative of the direction that does not exist is `0`. -/
def curvature (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  da i j - da j i - ∑ k, structureFunction he i j k x * a k
    - direction he u x ⬝ᵥ
        crossProduct (frameDeriv e i (direction he u) x) (frameDeriv e j (direction he u) x)

end SeibergWitten
