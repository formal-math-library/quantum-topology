/-
Homotopies of framings that are standard at infinity.
-/
import Canon.Manifold.Propagator

/-!
# Homotopies of framings that are standard at infinity

Configuration space integrals for a rational homology sphere `M` use framings of the complement of a
point `∞` of `M` that are the frame of translations of `ℝ³` near `∞`.  They depend on the framing
through its homotopy class only, where a homotopy must stay standard at infinity.

## Main definitions

* `Published2.FramingAtInfinity.IsHomotopic o e τ₀ τ₁`: the framings `τ₀` and `τ₁` of the complement
  of `e 0` are homotopic through framings that are standard at infinity.
-/

open scoped Manifold ContDiff

namespace Published2.FramingAtInfinity

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Two framings `τ₀` and `τ₁` of the complement of the point `∞ = e 0` of the oriented
three-manifold `(M, o)` are **homotopic relative to infinity**: there is a smooth family `F t` of
framings of the complement of `∞`, all of them standard at infinity within one radius, with
`F 0 = τ₀` and `F 1 = τ₁`.

See more: standard textbooks
Convention: framings are positive and smooth; their values at `∞` play no part; the parameter `t` of a family runs over the real line. -/
def IsHomotopic (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M)
    (τ₀ τ₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop :=
  ∃ (r : ℝ) (F : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
    (∀ t, IsStandardAtInfinity o e r (F t)) ∧
    (∀ v, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun q : ℝ × M => (⟨q.2, F q.1 q.2 v⟩ : TangentBundle (𝓡 3) M)) {q | q.2 ≠ e 0}) ∧
    ∀ p, p ≠ e 0 → F 0 p = τ₀ p ∧ F 1 p = τ₁ p

end Published2.FramingAtInfinity
