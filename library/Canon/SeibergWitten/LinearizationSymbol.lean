/-
The linearised Seiberg-Witten operator with gauge fixing, as a pointwise expression.
-/
import Canon.SeibergWitten.Dirac

/-!
# The linearised operator at a point

For a configuration `(ψ, A)` on a three-manifold, the linearisation of the Seiberg-Witten map
and the linearised gauge action with its formal adjoint combine into one first-order operator
`T_(ψ,A)` acting on triples `(φ, b, f)` of a spinor, an imaginary valued one-form `i b` and an
imaginary valued function `i f`:
`T (φ, i b, i f) = (D_A φ + (1/2) c(i b) ψ - (i f) ψ, q(ψ, φ) - ∗d(i b) + 2 d(i f),
2 d^*(i b) - i Im ⟨φ, ψ⟩)`.
In the frame model of `Canon/SeibergWitten/Dirac.lean` it is written here pointwise, on the
values and the derivatives along the frame of `φ`, `b` and `f`, with all imaginary quantities
divided by `i`.

## Main definitions

* `SeibergWitten.linearizationSpinor`, `SeibergWitten.linearizationForm`,
  `SeibergWitten.linearizationFunction`: the three components of `T_(ψ,A) (φ, i b, i f)`.
* `SeibergWitten.linearizationSymbol he u x ψ a J`: the operator on the first-order jet `J` of
  `(φ, b, f)`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The spinor component of the linearised operator at `x`:
`D_A φ + (1/2) c(i b) ψ - (i f) ψ`, where `c(i b) ψ` is `i` times Clifford multiplication of `ψ`
by the vector with components `b`, and the complex scalars act through the direction of `u`. -/
def linearizationSpinor (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (f : ℝ)
    (dφ : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] :=
  dirac he u x a φ dφ
    + (1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford b ψ)
    - f • spinorSMul (direction he u x) Complex.I ψ

/-- The one-form component of the linearised operator at `x`, divided by `i` and evaluated on
`e k`: `q(ψ, φ) (e k) / i - (∗ d b) (e k) + 2 e k f`, where
`(∗ d b) (e k) = (d b) (e (k+1), e (k+2))`, indices modulo three, and `db i j` is the derivative
along `e i` of the component `b j`. -/
def linearizationForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (db : Fin 3 → Fin 3 → ℝ) (df : Fin 3 → ℝ)
    (k : Fin 3) : ℝ :=
  (quadraticPolar (direction he u x) ψ φ (Pi.single k 1)).im
    - (db (k + 1) (k + 2) - db (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * b m)
    + 2 * df k

/-- The function component of the linearised operator at `x`, divided by `i`:
`2 d^* b - Im ⟨φ, ψ⟩`, where `d^* b = -∑ i, (e i (b i) + (div e i) b i)` is the formal adjoint of
the exterior derivative of functions for the volume of the frame. -/
def linearizationFunction (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (db : Fin 3 → Fin 3 → ℝ) : ℝ :=
  -2 * ∑ i, (db i i + frameDivergence he i x * b i)
    - (spinorInner (direction he u x) φ ψ).im

/-- The linearised Seiberg-Witten operator with gauge fixing `T_(ψ,A)` at the point `x`, for the
configuration with spinor value `ψ` and gauge field `A₀ + i a`.  The argument is the first-order
jet `J = ((φ, b, f), (dφ, db, df))` at `x` of a spinor `φ`, a real one-form `b` (components in
the frame) and a real function `f`, standing for the imaginary valued `i b` and `i f`; the value
is the triple of the spinor `D_A φ + (1/2) c(i b) ψ - (i f) ψ`, of the components of the one-form
`(q(ψ, φ) - ∗d(i b) + 2 d(i f)) / i` and of the function `(2 d^*(i b) - i Im ⟨φ, ψ⟩) / i`.
The direction of `u` is `0` where `u` vanishes. -/
def linearizationSymbol (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (linearizationSpinor he u x ψ a J.1.1 J.1.2.1 J.1.2.2 (fun i => (J.2 i).1),
    linearizationForm he u x ψ J.1.1 J.1.2.1 (fun i => (J.2 i).2.1) (fun i => (J.2 i).2.2),
    linearizationFunction he u x ψ J.1.1 J.1.2.1 (fun i => (J.2 i).2.1))

end SeibergWitten
