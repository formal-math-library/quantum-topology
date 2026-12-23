/-
Horizontal sections of a connection with values in a completed graded algebra.
-/
import Canon.RingTheory.GradedCompletion
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Connections with values in a completed graded algebra

A one-form `ω` on a manifold with values in the completion of a graded algebra, for instance in the
algebra of formal series in noncommuting letters, is a connection in the sense of Chen. Its
horizontal sections are the functions `g` with values in the same algebra that solve the equation
`dg = ω · g`.

## Main definitions

* `Published3.IsFormalHorizontalOn I ω g s`: the function `g` solves `dg = ω · g` on the set `s`.
-/

open GradedCompletion (component)

open scoped Manifold

namespace Published3

/-- The function `g` is, on the set `s`, a **horizontal section of the connection** `ω`: it solves
the equation `dg = ω · g`. Here `ω` is a one-form and `g` a function on the manifold `M`, both with
values in the completion of a graded algebra `A`. The equation is read degree by degree, after every
linear functional `φ` of `A`: at each point `x` of `s` the value of `φ` on the term of degree `d` of
`g` is differentiable along `s`, and its differential sends a tangent vector `v` to the value of `φ`
on the term of degree `d` of the product `ω_x(v) · g(x)`.

See more: bar-natan-vassiliev-invariants p.21
See more: cdm-vassiliev-book p.276
Convention: the differential of `g` is taken degree by degree after every linear functional, the usual differential when the graded pieces have finite dimension; `ω` is any one-form, as in Bar-Natan, not only a sum `∑ ω_j c_j` of closed forms times elements of degree one. -/
def IsFormalHorizontalOn {𝕜 K E H M A : Type*} [NontriviallyNormedField 𝕜] [NormedField K]
    [NormedAlgebra 𝕜 K] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M] [Ring A] [Algebra K A]
    [Module 𝕜 A] [IsScalarTower 𝕜 K A] {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜]
    (ω : (x : M) → TangentSpace I x →ₗ[𝕜] GradedCompletion 𝒜) (g : M → GradedCompletion 𝒜)
    (s : Set M) : Prop :=
  ∀ x ∈ s, ∀ (φ : A →ₗ[K] K) (d : ℕ), ∃ D : TangentSpace I x →L[𝕜] K,
    HasMFDerivWithinAt I 𝓘(𝕜, K) (fun y => φ (component 𝒜 d (g y))) s x D ∧
      ∀ v, D v = φ (component 𝒜 d (ω x v * g x))

end Published3
