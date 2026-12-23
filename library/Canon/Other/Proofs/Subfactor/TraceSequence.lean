import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme tracial states on increasing sequences of algebras

A compatible sequence of tracial states on `A 0 → A 1 → ⋯` is a tracial state on the inductive
limit. These states form a convex set, whose extreme points are classically those with factorial
von Neumann algebra. For the two towers of higher relative commutants of a subfactor this serves
as the ergodicity in Popa's strong amenability. It is a property of one sequence of algebras,
not extremality of a subfactor (`Canon.Subfactor.IsExtremal`), which compares two traces.

## Main definitions

* `Canon.Subfactor.IsExtremeTracialState`, on the tracial states `IsTracialStateOnTower`
-/

open scoped ComplexOrder

namespace Canon.Subfactor

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

/-- A tracial state on the inductive limit of `A 0 → A 1 → ⋯`: positive, normalised, tracial
functionals on the `A k` that are compatible with the maps. As for states of C⋆-algebras,
faithfulness is not required, so they form a convex set that is closed under pointwise limits. -/
def IsTracialStateOnTower (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)) (φ : ∀ k, A k →ₗ[ℂ] ℂ) : Prop :=
  (∀ k x, φ (k + 1) (ι k x) = φ k x) ∧ (∀ k, φ k 1 = 1) ∧
    (∀ k x y, φ k (x * y) = φ k (y * x)) ∧ ∀ k x, 0 ≤ φ k (star x * x)

/-- An extreme tracial state on the inductive limit of `A 0 → A 1 → ⋯`: an extreme point of the
real convex set of all its tracial states, faithful or not.



-/
def IsExtremeTracialState (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)) (φ : ∀ k, A k →ₗ[ℂ] ℂ) : Prop :=
  φ ∈ Set.extremePoints ℝ {ψ | IsTracialStateOnTower ι ψ}

/-- An extreme tracial state is a tracial state that is no proper mixture of two others. -/
theorem isExtremeTracialState_iff {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} :
    IsExtremeTracialState ι φ ↔ IsTracialStateOnTower ι φ ∧
      ∀ ψ χ, IsTracialStateOnTower ι ψ → IsTracialStateOnTower ι χ →
        ∀ t : ℝ, 0 < t → t < 1 →
          (∀ k x, φ k x = (t : ℂ) * ψ k x + (1 - t : ℂ) * χ k x) → ψ = φ := by
  refine and_congr_right fun _ => ⟨fun h ψ χ hψ hχ t h0 h1 he => ?_, fun h ψ hψ χ hχ hφ => ?_⟩
  · refine h hψ hχ ⟨t, 1 - t, h0, sub_pos.2 h1, add_sub_cancel t 1, ?_⟩
    funext k
    ext x
    simp [he, sub_mul]
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hφ
    obtain rfl : b = 1 - a := by linarith
    exact h ψ χ hψ hχ a ha (by linarith) fun k x => by simp [sub_mul]

end Canon.Subfactor
