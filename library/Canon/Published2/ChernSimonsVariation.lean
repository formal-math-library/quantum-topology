/-
The two-form of a path of connections whose integral is the change of the Chern–Simons functional.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The Chern–Simons functional along a path of connections

Let `η` be a path of connections on the trivial bundle over a surface `Y`, that is a path of
one-forms with values in a Lie algebra with an invariant form `⟨X, Y⟩`.  It is a connection on the
cylinder `[0, 1] × Y`, and its Chern–Simons functional is minus the integral over `t` of the
integrals over `Y` of the two-forms `⟨η ∧ dη/dt⟩`.  On a three-manifold with boundary `Y` the same
two-form gives the change of the Chern–Simons functional along a path of flat connections.

## Main definitions

* `Published2.ChernSimonsVariation.pathForm`: the two-form `⟨η ∧ dη/dt⟩` of a path of one-forms.
-/

namespace Published2.ChernSimonsVariation

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two-form `⟨η ∧ dη/dt⟩` at the time `t` of a path `η` of one-forms with values in `𝔸`, for a
bilinear form `⟨X, Y⟩ = B X Y` on `𝔸`: on two tangent vectors `u`, `v` it is
`⟨η u, dη/dt v⟩ - ⟨η v, dη/dt u⟩`.  The Chern–Simons functional of the path, as a connection on a
cylinder, is minus the integral of these two-forms over the surface and the time.

See more: freed-classical-chern-simons p.23
Convention: a connection on the trivial bundle is a one-form with values in the Lie algebra, the source's case with a section `q`; `B` is any continuous bilinear map, in the source an invariant symmetric form, for matrices `trace (X Y)`; the derivative is taken at each point and is zero where the path has none. -/
noncomputable def pathForm (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V)
    (η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (t : ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V :=
  Manifold.wedgeOne I B (η t) fun x => deriv (fun s => η s x) t

end Published2.ChernSimonsVariation
