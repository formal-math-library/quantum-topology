import Canon.Other.Proofs.Manifold.SeibergWitten.Spinor
import Canon.Other.Proofs.Manifold.SobolevForm

/-!
# The perturbed Seiberg–Witten equations in a frame

A configuration is a spinor and the coefficients `a` of the imaginary one-form `i a` by which the
connection on the determinant line differs from the projected one. A perturbation is a closed
imaginary two-form `i μ`, stored as the real form `μ`. The equations, the action of gauge
transformations, the linearisation with gauge fixing and suitable perturbations are defined here.

## Main definitions

* `Canon.SeibergWitten.Configuration`, `IsConfiguration`, `starCurvature`, `IsMonopole`;
* `Canon.SeibergWitten.IsGaugeTransformation`, `gaugeAct`, `GaugeEquivalent`, `IsIrreducible`;
* `Canon.SeibergWitten.Deformation`, `linearization`, `IsNondegenerate`;
* `Canon.SeibergWitten.perturbationSpace`, `IsSuitable`.
-/

noncomputable section

open Matrix Complex
open scoped Manifold ContDiff

namespace Canon.SeibergWitten

/-- The fields of which configurations consist, written in the frame: a field of matrices and
the coefficients `a` of a connection, which is the projected connection plus `i a`. Those that are
configurations of a spin^c structure are singled out by `IsConfiguration`. -/
abbrev Configuration (M : Type) : Type :=
  (M → Matrix (Fin 2) (Fin 2) ℂ) × (M → Fin 3 → ℝ)

/-- The spinor field of a pair. -/
abbrev Configuration.spinor {M : Type} (c : Configuration M) : M → Matrix (Fin 2) (Fin 2) ℂ :=
  c.1

/-- The coefficients of the connection one-form of a pair. -/
abbrev Configuration.form {M : Type} (c : Configuration M) : M → Fin 3 → ℝ :=
  c.2

@[simp]
theorem Configuration.spinor_mk {M : Type} (ψ : M → Matrix (Fin 2) (Fin 2) ℂ)
    (a : M → Fin 3 → ℝ) : Configuration.spinor (ψ, a) = ψ :=
  rfl

@[simp]
theorem Configuration.form_mk {M : Type} (ψ : M → Matrix (Fin 2) (Fin 2) ℂ)
    (a : M → Fin 3 → ℝ) : Configuration.form (ψ, a) = a :=
  rfl

theorem Configuration.ext {M : Type} {c c' : Configuration M} (h : c.spinor = c'.spinor)
    (h' : c.form = c'.form) : c = c' :=
  Prod.ext h h'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  (e : PositiveFrame o) (u : SmoothNonsingularField 3 M)

/-- A configuration of class `Cⁿ` of the spin^c structure of `u`: a spinor field and a connection
on the determinant line, both of class `Cⁿ`, the connection being the projected one plus `i a`.

-/
structure IsConfiguration (n : ℕ∞) (c : Configuration M) : Prop where
  /-- The spinor lies in the spinor bundle. -/
  isSpinor : IsSpinor e u c.spinor
  /-- The spinor is of class `Cⁿ`. -/
  contMDiff_spinor : ∀ r s, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) n fun x => c.spinor x r s
  /-- The connection is of class `Cⁿ`. -/
  contMDiff_form : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) n fun x => c.form x j

/-- The imaginary part of `∗(F_A + η)` in the coframe, for `η = i μ`. -/
def starCurvature (a : M → Fin 3 → ℝ) (μ : TwoForm M) (x : M) (j : Fin 3) : ℝ :=
  e.hodgeTwoForm (referenceCurvature e u) x j + e.curl a x j + e.hodgeTwoForm μ x j

/-- A monopole of class `Cⁿ`, `n ≥ 1`, of the perturbation `η = i μ`: a configuration with
harmonic spinor whose curvature satisfies `∗(F_A + η) = q(ψ) / 2`.

-/
structure IsMonopole (n : ℕ∞) (μ : TwoForm M) (c : Configuration M) : Prop where
  /-- It is a configuration. -/
  isConfiguration : IsConfiguration e u n c
  /-- The spinor is harmonic. -/
  dirac_eq_zero : ∀ x, dirac e u c.form c.spinor x = 0
  /-- The curvature equation. -/
  starCurvature_eq : ∀ x j,
    starCurvature e u c.form μ x j = quadratic (c.spinor x) (c.spinor x) j / 2
  /-- The fields are differentiable. -/
  one_le : 1 ≤ n

/-- A gauge transformation of class `Cⁿ`: an `n` times continuously differentiable function with
values in the unit circle.

-/
structure IsGaugeTransformation (n : ℕ∞) (γ : M → ℂ) : Prop where
  /-- The map is of class `Cⁿ`. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) n γ
  /-- The values have absolute value one. -/
  norm_eq_one : ∀ x, ‖γ x‖ = 1

/-- The action `(ψ, A) ↦ (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` of a gauge transformation.

-/
def gaugeAct (γ : M → ℂ) (c : Configuration M) : Configuration M :=
  (fun x => (γ x)⁻¹ • c.spinor x, fun x k => c.form x k + 2 * ((γ x)⁻¹ * e.deriv γ k x).im)

/-- Two configurations are gauge equivalent when a gauge transformation carries one to the other.

-/
def GaugeEquivalent (c c' : Configuration M) : Prop :=
  ∃ γ, IsGaugeTransformation 2 γ ∧ gaugeAct e γ c = c'

/-- A configuration is irreducible when only the trivial gauge transformation fixes it.

-/
def IsIrreducible (c : Configuration M) : Prop :=
  ∀ γ, IsGaugeTransformation 2 γ → gaugeAct e γ c = c → γ = 1

/-- An infinitesimal deformation `(φ, i b, i f)`: a spinor, the coefficients of a one-form, and a
function. -/
abbrev Deformation (M : Type) : Type :=
  (M → Matrix (Fin 2) (Fin 2) ℂ) × (M → Fin 3 → ℝ) × (M → ℝ)

/-- A C¹ element `(φ, i b, i f)` of the domain `C^∞(M, E ⊕ iℝ)` of the rolled-up operator
`T` of (I, 13), where `E = S ⊕ iT*M`: a spinor of `u`, an imaginary one-form and an imaginary
function. By regularity the kernel of `T` is the same on `C¹` as on `C^∞`. -/
def IsC1Deformation (t : Deformation M) : Prop :=
  IsSpinor e u t.1 ∧
    (∀ r s, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) 1 fun x => t.1 x r s) ∧
    (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) 1 fun x => t.2.1 x j) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ) 1 t.2.2

variable {e u} in
/-- The spinor part lies in the spinor bundle. -/
theorem IsC1Deformation.isSpinor {t : Deformation M} (h : IsC1Deformation e u t) :
    IsSpinor e u t.1 :=
  h.1

variable {e u} in
/-- The spinor part is continuously differentiable. -/
theorem IsC1Deformation.contMDiff_spinor {t : Deformation M} (h : IsC1Deformation e u t) :
    ∀ r s, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) 1 fun x => t.1 x r s :=
  h.2.1

variable {e u} in
/-- The form part is continuously differentiable. -/
theorem IsC1Deformation.contMDiff_form {t : Deformation M} (h : IsC1Deformation e u t) :
    ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) 1 fun x => t.2.1 x j :=
  h.2.2.1

variable {e u} in
/-- The function part is continuously differentiable. -/
theorem IsC1Deformation.contMDiff_function {t : Deformation M} (h : IsC1Deformation e u t) :
    ContMDiff (𝓡 3) 𝓘(ℝ) 1 t.2.2 :=
  h.2.2.2

/-- The rolled-up linearised operator `T` at a configuration: on `(φ, a, f) = (φ, i b, i f)` it
has the components `D_A φ + c(a) ψ / 2 - f ψ`, `q(ψ, φ) - ∗da + 2 df` and
`2 d∗a - i Im ⟨φ, ψ⟩`, the last two by their imaginary parts.

-/
def linearization (c : Configuration M) (t : Deformation M) : Deformation M :=
  (fun x => dirac e u c.form t.1 x + (1 / 2 : ℂ) • (pauliVector (t.2.1 x) * c.spinor x) -
      (I * t.2.2 x) • c.spinor x,
    fun x j => quadratic (c.spinor x) (t.1 x) j - e.curl t.2.1 x j + 2 * e.deriv t.2.2 j x,
    fun x => -2 * e.divergence t.2.1 x - ((c.spinor x).conjTranspose * t.1 x).trace.im)

/-- An irreducible monopole of a closed manifold is non-degenerate when its linearised operator
is invertible.

-/
structure IsNondegenerate [T2Space M] [CompactSpace M] (μ : TwoForm M) (c : Configuration M) :
    Prop where
  /-- It is a monopole. -/
  isMonopole : IsMonopole e u 1 μ c
  /-- It is irreducible. -/
  isIrreducible : IsIrreducible e c
  /-- The linearised operator has no kernel. -/
  eq_zero_of_linearization : ∀ t, IsC1Deformation e u t → linearization e u c t = 0 → t = 0

/-- The restricted perturbation space `Pₖ(σ)` of a closed manifold, `k ≥ 2`, by the real forms `μ`
of `η = i μ`: closed forms of class `L²ₖ` with `2πi c(σ) ≠ [η]`. As `c(σ) = -[F]/2π` for the
curvature `i F` of the projected connection, this says that `F + μ` is not exact: no one-form `a`
has `∗(F + da + μ) = 0`.

-/
def perturbationSpace [T2Space M] [CompactSpace M] (k : ℕ) : Set (TwoForm M) :=
  {μ | 2 ≤ k ∧ IsSobolevTwoForm k μ ∧ IsContinuousTwoForm μ ∧ IsClosedTwoForm μ ∧
    ¬∃ a : M → Fin 3 → ℝ, (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) 1 fun x => a x j) ∧
      ∀ x j, starCurvature e u a μ x j = 0}

/-- A perturbation is suitable when it lies in the restricted perturbation space and its moduli
space consists of finitely many gauge classes, all irreducible and non-degenerate.

-/
structure IsSuitable [T2Space M] [CompactSpace M] (k : ℕ) (μ : TwoForm M) : Prop where
  /-- The perturbation is in the restricted space. -/
  mem_perturbationSpace : μ ∈ perturbationSpace e u k
  /-- There are finitely many gauge classes of monopoles. -/
  exists_finite : ∃ S : Set (Configuration M), S.Finite ∧
    ∀ c, IsMonopole e u 1 μ c → ∃ c' ∈ S, GaugeEquivalent e c c'
  /-- All monopoles are irreducible. -/
  isIrreducible : ∀ c, IsMonopole e u 1 μ c → IsIrreducible e c
  /-- All monopoles are non-degenerate. -/
  isNondegenerate : ∀ c, IsMonopole e u 1 μ c → IsNondegenerate e u μ c

end Canon.SeibergWitten
