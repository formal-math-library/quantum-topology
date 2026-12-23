/-
The generator of the spectral flow of a gapped path of Hamiltonians and the unitaries it generates.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The spectral flow

For a path of Hamiltonians `H` and an integrable weight `W`, the generator of the spectral flow
is `D = ∫ W t • exp (i t H) H' exp (-i t H) dt`. The flow is the conjugation by the solution of
`-i U' = D U`. When `∫ W t exp (i ω t) dt = i / ω` for `γ ≤ |ω|`, as for the function `W` of a
weight, it carries the spectral projection of a part of the spectrum separated by a gap `γ` along
the path. A propagator of `D` solves `U' = -i D U`, so conjugation by it is the flow of `-W`.

## Main definitions

* `Quantum.SpectralFlow.IsWeight`: the weights `w` of the source's assumption.
* `Quantum.SpectralFlow.filter`: the function `W` of tail integrals of `w`.
* `Quantum.SpectralFlow.generator`: the generator `D`.
* `Quantum.SpectralFlow.IsPropagator`: the unitary solutions of `U' = -i D U` on `[0, 1]`.
* `Quantum.SpectralFlow.flow`: the flow `a ↦ U* a U` of a path of Hamiltonians, `-i U' = D U`.
* `Quantum.SpectralFlow.spectralProjection`: the spectral projection of a set of spectral values.
-/

open MeasureTheory Set Complex

namespace Quantum.SpectralFlow

/-- A weight `w` of the spectral flow at gap `γ`: real, integrable, of integral one, with
Fourier transform zero for `|ω| ≥ γ`.

See more: bmns-automorphic-equivalence-within p.6
Convention: `γ` is positive in use; for `γ ≤ 0` no function qualifies, the transform at `0` being one. -/
structure IsWeight (γ : ℝ) (w : ℝ → ℝ) : Prop where
  integrable : Integrable w
  integral_eq_one : ∫ t, w t = 1
  fourier_eq_zero : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (w t : ℂ) * exp (-(I * ω * t)) = 0

/-- The function `W` of a weight `w`: `∫_t^∞ w` for `0 ≤ t` and `-∫_{-∞}^t w` for `t < 0`.

See more: bmns-automorphic-equivalence-within p.8
Convention: meant for integrable `w`; an integral that does not converge is `0`. -/
noncomputable def filter (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ u in Ioi t, w u else -∫ u in Iic t, w u

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The generator of the spectral flow: `∫ W t • exp (i t H) H' exp (-i t H) dt`.

See more: bmns-automorphic-equivalence-within p.9
Convention: written for any `W`; meant for self-adjoint `H`, integrable `W` and a complete algebra; where the integrand is not integrable or the algebra is not complete the value is `0`. -/
noncomputable def generator (W : ℝ → ℝ) (H H' : A) : A :=
  ∫ t : ℝ, (W t : ℂ) • (NormedSpace.exp ((I * t) • H) * H' * NormedSpace.exp (-((I * t) • H)))

section Propagator

variable {A : Type*} [CStarAlgebra A]

/-- The path `U` is the unitary propagator of `D` from the time `s` in `[0, 1]`: its values on
`[0, 1]` are unitary, `U s = 1`, and there it is differentiable with `U' t = -i D t U t`.

See more: bmns-automorphic-equivalence-within p.17
Convention: the path of a time-dependent Hamiltonian may be any path in a C⋆-algebra, being self-adjoint where a propagator exists; derivatives are those of the norm, one-sided at the ends of `[0, 1]`. -/
structure IsPropagator (D : ℝ → A) (s : ℝ) (U : ℝ → A) : Prop where
  mem_Icc : s ∈ Icc (0 : ℝ) 1
  mem_unitary : ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ unitary A
  apply_self : U s = 1
  hasDerivWithinAt : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt U ((-I) • (D t * U t)) (Icc 0 1) t

open scoped Classical in
/-- The spectral flow of the path of Hamiltonians `H` for the function `W`, as a two-parameter
family: `flow W H 0 t` is the source's flow `a ↦ U t* a U t`, where the unitaries `U` solve
`-i U' = D U` on `[0, 1]` with `U 0 = 1` for `D r = generator W (H r) (H' r)`, and `flow W H s t`
is the cocycle of that flow from `s` to `t`, the conjugation by the same equation's solution that
is `1` at `s`; so `U` is the propagator of `-D`.

See more: bmns-automorphic-equivalence-within p.16; bmns-automorphic-equivalence-within p.7
Convention: `s = 0` gives the source's flow, unitaries `1` at `0`; another `s` gives the cocycle `α_{s,t}` with `α_{0,t} = α_{0,s} ∘ α_{s,t}`; `H'` is the derivative within the closed unit interval; a C¹ self-adjoint path and an integrable `W` have one such `U`; without one, or for `t` outside it, the identity. -/
noncomputable def flow (W : ℝ → ℝ) (H : ℝ → A) (s t : ℝ) (a : A) : A :=
  if h : t ∈ Icc (0 : ℝ) 1 ∧
      ∃ U, IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) s U then
    star (h.2.choose t) * a * h.2.choose t
  else a

end Propagator

section SpectralProjection

-- the scalars are the normed field `ℂ`, as on `EuclideanSpace`
attribute [local instance 2000] NormedField.toNormedCommRing

variable {ι : Type*} [Fintype ι]

/-- The spectral projection of `H` on a set `I` of real numbers, in use an interval that holds an
isolated part of the spectrum: the orthogonal projection onto the span of the eigenvectors with
eigenvalue in `I`.

See more: bmns-automorphic-equivalence-within p.6
Convention: stated for a finite-dimensional space, where the spectral measure is the sum over eigenvalues, and any set `I`; for an operator that is not self-adjoint it is still the projection onto that span. -/
noncomputable def spectralProjection (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (I : Set ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (⨆ e ∈ I, Module.End.eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (e : ℂ)).starProjection

end SpectralProjection

end Quantum.SpectralFlow
