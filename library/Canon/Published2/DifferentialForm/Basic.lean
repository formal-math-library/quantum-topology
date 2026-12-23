/-
Functions as differential forms of degree zero, the differential of a function, and the pullback
of differential forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Zero-forms, differentials and pullbacks

A differential form of degree `k` on a manifold `M`, with values in a real normed space `V`, is a
family of continuous alternating maps `η x : TangentSpace I x [⋀^Fin k]→L[ℝ] V`; smoothness is the
separate condition `Manifold.IsSmoothForm`.

## Main definitions

* `Published2.DifferentialForm.ofFunction I f`: the function `f` as a form of degree zero.
* `Published2.DifferentialForm.differential I f`: the one-form `df`.
* `Published2.DifferentialForm.pullback I J g η`: the pullback `g^* η`.
-/

open scoped Manifold

noncomputable section

namespace Published2.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function `f` on a manifold, with values in a normed space, as a differential form of degree
zero: at `x` it is the alternating map of no variables with value `f x`.

See more: standard textbooks
Convention: `f` is any function; the form is smooth when `f` is. -/
def ofFunction (f : M → V) : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V := fun x =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

/-- The differential `df` of a function `f` on a manifold, with values in a normed space: the
one-form whose value on a tangent vector is the derivative of `f` along it.

See more: standard textbooks
Convention: where `f` is not differentiable, `df` is zero. -/
def differential (f : M → V) : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V := fun x =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) V (0 : Fin 1)
    (mfderiv I 𝓘(ℝ, V) f x)

/-- The pullback `g^* η` of a differential form `η` on `N` along a map `g : M → N`: on tangent
vectors at `x` it takes the value of `η` at `g x` on their images under the derivative of `g`.

See more: standard textbooks
Convention: where `g` is not differentiable its derivative is taken to be zero. -/
def pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {k : ℕ} (g : M → N) (η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] V) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V :=
  Manifold.pullback I J g η

end Published2.DifferentialForm
