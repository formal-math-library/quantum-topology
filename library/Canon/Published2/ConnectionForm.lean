/-
The connection form of a covariant derivative in a local trivialization.
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Connection forms

In a local trivialization of a vector bundle a covariant derivative is `d + ω`, for a one-form `ω`
with values in the endomorphisms of the model fibre.

## Main definition

* `Published2.IsConnectionForm cov e ω`: the one-form `ω` is the connection form of the covariant
  derivative `cov` in the trivialization `e`.
-/

open Bundle
open scoped Manifold

namespace Published2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The one-form `ω` with values in the endomorphisms of the model fibre is the **connection form**
of the covariant derivative `∇` in the local trivialization `e` of the bundle: in the trivialization
`∇_v s = ds(v) + ω(v) s`, for every section `s` and every tangent vector `v`.

Original citation: Donaldson, Kronheimer, The Geometry of Four-Manifolds.
See more: standard notion (Nicolaescu, Lectures on the Geometry of Manifolds, Section 3.3.1,
(3.3.3)-(3.3.4)) -/
def IsConnectionForm (cov : CovariantDerivative I F V) (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (ω : (x : M) → TangentSpace I x →L[𝕜] F →L[𝕜] F) : Prop :=
  ∀ x ∈ e.baseSet, ∀ s : (x : M) → V x, MDiffAt (T% s) x → ∀ v : TangentSpace I x,
    e.linearMapAt 𝕜 x (cov s x v) =
      d% (fun y ↦ e.linearMapAt 𝕜 y (s y)) x v + ω x v (e.linearMapAt 𝕜 x (s x))

end Published2
