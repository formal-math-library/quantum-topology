/-
The Chern–Weil four-form and the Chern–Simons three-form of a one-form with values in an algebra.
-/
import Canon.Manifold.Dolbeault

/-!
# The Chern–Weil and the Chern–Simons form of a matrix of one-forms

In a trivialisation of the bundle, a connection is a one-form `A` with values in an algebra, such as
an algebra of matrices, and its curvature is `F = dA + A ∧ A`. For a trace `τ` on the algebra, the
four-form `τ (F ∧ F)` is the exterior derivative of the three-form `τ (A ∧ dA + ⅔ A ∧ A ∧ A)`.

## Main definitions

* `Published2.ChernWeil.chernWeilForm I τ A`: the Chern–Weil form `τ (F ∧ F)`.
* `Published2.ChernWeil.chernSimonsForm I τ A`: the Chern–Simons form `τ (A ∧ dA + ⅔ A ∧ A ∧ A)`.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Published2.ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **Chern–Weil four-form** `τ (F ∧ F)` of a one-form `A` with values in the algebra `𝔸`, for a
trace `τ` on `𝔸` and the curvature `F = dA + A ∧ A`.

See more: freed-classical-chern-simons p.11
Convention: for a connection in a trivialisation with values in an algebra, and the invariant form `⟨a, b⟩ = τ (a b)`; the general case is `LieGroup.invariantForms.chernWeilForm`. Where `A` is not differentiable, `dA` is zero. -/
def chernWeilForm (τ : {τ : 𝔸 →L[ℝ] V // ∀ a b, τ (a * b) = τ (b * a)})
    (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (x : M) :
    TangentSpace I x [⋀^Fin 4]→L[ℝ] V :=
  let F := Manifold.extDeriv I A + Manifold.wedgeOne I (.mul ℝ 𝔸) A A
  τ.1.compContinuousAlternatingMap (Manifold.wedgeForms F F x)

/-- The **Chern–Simons three-form** `τ (A ∧ dA + ⅔ A ∧ A ∧ A)` of a one-form `A` with values in the
algebra `𝔸`, for a trace `τ` on `𝔸`.

See more: freed-remarks-chern-simons p.5
See more: freed-classical-chern-simons p.11
See more: freed-remarks-chern-simons p.6
Convention: for a connection in a trivialisation with values in an algebra, and the invariant form `⟨a, b⟩ = τ (a b)`. Where `A` is not differentiable, `dA` is zero. -/
def chernSimonsForm (τ : {τ : 𝔸 →L[ℝ] V // ∀ a b, τ (a * b) = τ (b * a)})
    (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (x : M) :
    TangentSpace I x [⋀^Fin 3]→L[ℝ] V :=
  τ.1.compContinuousAlternatingMap ((Manifold.wedgeOne I (.mul ℝ 𝔸) A (Manifold.extDeriv I A) +
    (2 / 3 : ℝ) • Manifold.wedgeOne I (.mul ℝ 𝔸) A (Manifold.wedgeOne I (.mul ℝ 𝔸) A A)) x)

end Published2.ChernWeil
