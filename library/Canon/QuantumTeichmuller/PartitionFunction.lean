import Canon.QuantumTeichmuller.OrderedTriangulation
import Canon.StateIntegral.ComplexDilogarithm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.Basic

/-!
# The partition function of the Teichmüller TQFT

A shaped tetrahedron has as its weight a distribution on `ℝ⁴`, one variable for each side: a delta
function of `x₀ - x₁ + x₂` times a factor made of Faddeev's quantum dilogarithm.  The partition
function of a shaped triangulation is the product of the weights, with one variable for each face,
integrated over the variables of the internal faces.  Here the product of the delta functions is
the constraint measure on the common zero set of the forms `x₀ - x₁ + x₂`, and the distribution
is paired with a test function of the variables of the boundary faces.  The integral may converge
only as an oscillatory one, so it is read as the limit of integrals damped by Gaussians of the face
variables; where it converges absolutely this is the integral itself.

## Main definitions

* `QuantumTeichmuller.deltaFactor`: the delta factor of a tetrahedron, a measure on `ℝ⁴`.
* `QuantumTeichmuller.tetrahedralWeight`: the weight of a tetrahedron, a distribution on `ℝ⁴`.
* `OrderedTriangulation.constraintMeasure`: the product of the delta factors.
* `OrderedTriangulation.Shape.IsConvergent`: the partition function converges.
* `OrderedTriangulation.gaussianDamping`: the Gaussian that damps the integral.
* `OrderedTriangulation.Shape.partitionFunction`: the partition function.
-/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap Topology

namespace QuantumTeichmuller

/-- The function that multiplies `δ(x₀ + x₂ - x₁)` in the weight of a shaped tetrahedron of sign
`ε`, at the values `x i` of the variables of the sides opposite to the vertices `i`.  For `ε = 1`
it is `exp (2πi (x₃ - x₂)(x₀ + α₃ Q / (2i)) + πi φ / (4ℏ)) / Φ_b(x₃ - x₂ + (1 - α₁) Q / (2i))`,
where `Q = b + b⁻¹ = ℏ ^ (-1/2)` and `φ = α₁ α₃ + (α₁ - α₃) / 3 - (2ℏ + 1) / 6`, and for `ε = -1`
its complex conjugate.  Here `π α₁` is the angle at the edge joining the vertices `2`, `3`, and
`π α₃` that at the edge joining `1`, `2`. -/
def tetrahedralFactor (b : ℂ) (ε : ℤˣ) (α₁ α₃ : ℝ) (x : Fin 4 → ℝ) : ℂ :=
  let Q : ℂ := b + b⁻¹
  let ħ : ℂ := (Q ^ 2)⁻¹
  let φ : ℂ := α₁ * α₃ + (α₁ - α₃) / 3 - (2 * ħ + 1) / 6
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x 3 - x 2) *
      (x 0 + α₃ * Q / (2 * Complex.I)) + Real.pi * Complex.I * φ / (4 * ħ)) /
    Complex.faddeevPhiC b (x 3 - x 2 + (1 - α₁) * Q / (2 * Complex.I))
  if ε = 1 then w else starRingEnd ℂ w

/-- The **delta factor** `δ(x₀ + x₂ - x₁)` of a tetrahedron, as a measure on the values of the
variables of its four sides: Lebesgue measure of `(x₀, x₂, x₃)` carried to the hyperplane
`x₁ = x₀ + x₂`, so that its product with Lebesgue measure of `x₀ + x₂ - x₁` is that of `ℝ⁴`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.11 -/
def deltaFactor : Measure (Fin 4 → ℝ) :=
  Measure.map (fun y : Fin 3 → ℝ => ![y 0, y 0 + y 1, y 1, y 2]) volume

/-- The **weight** `Z_ℏ(T)` of a shaped tetrahedron of sign `ε`, a distribution on `ℝ⁴`: the
kernel `δ(x₀ + x₂ - x₁)` times the factor `tetrahedralFactor b ε α₁ α₃`, paired with `φ`: the
integral of their product against the delta factor.  With these weights a shaped 2–3 move changes
the partition function by a phase only
(`QuantumTeichmuller.partitionFunction_pachner_gauge_proved`).

See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: indices of the `α`s disagree on the page; `α₁`, `α₃` are those of the edges `23`, `12`, as the charged operator of p.19 needs; `b + b⁻¹ > 0` stands for `ℏ ^ (-1/2)`; the value is `0` for `φ` that are not integrable against it. -/
def tetrahedralWeight (b : ℂ) (ε : ℤˣ) (α₁ α₃ : ℝ) (φ : (Fin 4 → ℝ) → ℂ) : ℂ :=
  ∫ x, tetrahedralFactor b ε α₁ α₃ x * φ x ∂deltaFactor

namespace OrderedTriangulation

variable (X : OrderedTriangulation)

instance : Fintype X.BoundaryFace := Fintype.ofFinite _

/-- The linear forms of the delta factors: `x ↦ x(∂₀t) - x(∂₁t) + x(∂₂t)` for each tetrahedron
`t`. -/
def faceForms : (X.Face → ℝ) →ₗ[ℝ] X.Tet → ℝ :=
  LinearMap.pi fun t =>
    (LinearMap.proj (X.face t 0) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 1) +
      LinearMap.proj (X.face t 2)

open Classical in
/-- A linear right inverse of the forms of the delta factors, when they are independent. -/
def faceSection : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ :=
  if h : Function.Surjective X.faceForms then
    (X.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h)).choose
  else 0

open Classical in
/-- The product over the tetrahedra of the delta functions of `x(∂₀t) - x(∂₁t) + x(∂₂t)`, as a
measure on the space of face variables.  With functions that tend to the delta function, the
products tend to this measure
(`QuantumTeichmuller.OrderedTriangulation.tendsto_integral_prod_faceForms`).

It is the measure on the common zero set which integrates with Lebesgue measure of the values of the
forms to Lebesgue measure of the face variables.  It is obtained by projecting Lebesgue measure of
the points whose forms lie in the unit cube along a linear right inverse of the forms.

See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: the product of delta functions is defined when the forms are linearly independent; otherwise the measure is `0`, outside the domain. -/
def constraintMeasure : Measure (X.Face → ℝ) :=
  if Function.Surjective X.faceForms then
    Measure.map (fun x => x - X.faceSection (X.faceForms x))
      (volume.restrict (X.faceForms ⁻¹' Set.Icc 0 1))
  else 0

/-- The values of the face variables on the faces of the boundary. -/
def boundaryValues (x : X.Face → ℝ) (s : X.BoundaryFace) : ℝ :=
  x (X.face s.1.1 s.1.2)

variable {X}

/-- The Gaussian of the face variables that damps the integral of a partition function. -/
def gaussianDamping (ε : ℝ) (x : X.Face → ℝ) : ℝ :=
  Real.exp (-ε * ∑ f, x f ^ 2)

/-- The product of the tetrahedral weights, without the delta factors, as a function of the face
variables. -/
def Shape.integrand (α : X.Shape) (b : ℂ) (x : X.Face → ℝ) : ℂ :=
  ∏ t, tetrahedralFactor b (X.sign t) (α.angle t 0 / Real.pi) (α.angle t 2 / Real.pi)
    fun i => x (X.face t i)

/-- The partition function of a shaped triangulation **converges**, that is, it is a well-defined
tempered distribution of the variables of the boundary faces, at a parameter of the Teichmüller
TQFT, `0 < re b` with `b + b⁻¹` real, so that `ℏ = (b + b⁻¹) ^ (-2)` is positive: the delta factors
are independent, and for every Schwartz function of the boundary variables the integrals of its
product with the weights, damped by `exp (-ε ∑ x²)` over the face variables, converge absolutely and
tend to a limit as `ε` tends to `0` from above.

It does so on every admissible triangulation.  There the limit is the source's push-forward: the
product of the weights extends continuously to functions that decay in the boundary variables only,
and is evaluated at functions of these (`Shape.isConvergent_iff_exists_pushforward`).

See more: andersen-kashaev-tqft-quantum-teichmuller p.23
See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: `b` belongs to an `ℏ > 0`; by Banach–Steinhaus the limits form a tempered distribution; for delta factors p.10's condition on wave front sets is independence; the product is extended to functions that do not decay by damping, which gives the integral where it converges absolutely. -/
def Shape.IsConvergent (α : X.Shape) (b : ℂ) : Prop :=
  Function.Surjective X.faceForms ∧
    (∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable
        (fun x => α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x)
        X.constraintMeasure) ∧
      ∃ z : ℂ, Tendsto (fun ε : ℝ => ∫ x, α.integrand b x * φ (X.boundaryValues x) *
        gaussianDamping ε x ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 z)) ∧
    0 < b.re ∧ (b + b⁻¹).im = 0

/-- The **partition function** `Z_ℏ(X)` of a shaped triangulation, paired with the function `φ` of
the variables of the boundary faces: the product of the tetrahedral weights with `φ`, integrated
over all face variables, the integral being the limit as `ε` tends to `0` from above of those
damped by `exp (-ε ∑ x²)`.  For a closed triangulation the number `Z_ℏ` is the value at `φ = 1`.

It is the distribution of the source's main theorem.  One tetrahedron has the value printed there
(`Shape.partitionFunction_oneTetrahedron`), and the only `*`-functor with this value on one
tetrahedron takes an admissible triangulation of level `ℓ` to `exp (iπℓ/(4ℏ))` times the partition
function (`Shape.functorValue_eq_partitionFunction`).  On an admissible triangulation it is the
push-forward of the product of the weights (`Shape.isConvergent_iff_exists_pushforward`).

The limit gives p.26's tetrahedron with one gluing its product of delta functions.  With the phase
of the level the value is `QuantumTeichmuller.leveledPartitionFunction`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.11
See more: andersen-kashaev-tqft-quantum-teichmuller p.23
Convention: this is `Z_ℏ(X)` of p.11, without the level's phase; a closed triangulation is paired with `1`; the distribution is the damped limit, which is the integral where that converges absolutely; outside the domain (no limit, dependent forms, or `b` outside the regime of `IsConvergent`) it is a default. -/
def Shape.partitionFunction (α : X.Shape) (b : ℂ) (φ : (X.BoundaryFace → ℝ) → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure

end OrderedTriangulation

end QuantumTeichmuller

end
