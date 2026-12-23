import Canon.Other.Proofs.Lemmas.Algebra.Laurent.TorsionModule
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedExtension

/-!
# Monodromy of the twist of a cocycle

Where the sums of a cocycle along the small loops around a set are `±1`, the twist by a unit `u`
with `u - 1` a unit has unit monodromy, and so has its inverse.

## Main results

* `Canon.hasUnitMonodromy_ofCocycle`
* `Canon.LaurentQuotient.isUnit_rootUnit_sub_one`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {D : Set X}

namespace EdgeTwist

variable {φ : SingularSimplex X 1 → ℤ}

/-- The inverse of the twist of a cocycle is its twist by the inverse unit. -/
lemma ofCocycle_inv (u : Rˣ) (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) :
    (EdgeTwist.ofCocycle u φ hφ).inv = EdgeTwist.ofCocycle u⁻¹ φ hφ :=
  eq_of_val_eq fun σ ↦ (inv_zpow u (φ σ)).symm

/-- A cocycle pulls back to a cocycle. -/
lemma coboundary_comp_eq_zero {Z : Type} [TopologicalSpace Z]
    (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) (f : C(Z, X)) :
    (EdgeTwist.trivial Z ℤ).coboundary 1 (fun σ ↦ φ (f.comp σ)) = 0 :=
  ((EdgeTwist.trivial X ℤ).coboundary_comap f φ).trans (funext fun _ ↦ congrFun hφ _)

end EdgeTwist

/-- Where the loops around `D` have sums `±1` and `u - 1` is a unit, the twist of a cocycle by `u`
and its inverse have unit monodromy. -/
theorem hasUnitMonodromy_ofCocycle {φ : SingularSimplex ↥Dᶜ 1 → ℤ}
    (hφ : (EdgeTwist.trivial ↥Dᶜ ℤ).coboundary 1 φ = 0) {x : X} (hx : x ∈ D)
    (hn : ∀ (V : Set X) (U : Fin 4 → Set ↥Dᶜ) (γ : Fin 4 → SingularSimplex ↥Dᶜ 1),
      IsFlatBox D V → (V ∩ D).Nonempty → IsCyclicCover U → ⋃ i, U i = Subtype.val ⁻¹' V →
        IsCyclicLoop U γ → IsUnit (∑ i, φ (γ i)))
    {u : Rˣ} (hu : IsUnit ((u : R) - 1)) :
    HasUnitMonodromy (EdgeTwist.ofCocycle u φ hφ) x ∧
      HasUnitMonodromy (EdgeTwist.ofCocycle u φ hφ).inv x := by
  have hu' : IsUnit (((u⁻¹ : Rˣ) : R) - 1) := by
    have h : ((u⁻¹ : Rˣ) : R) - 1 = -(((u⁻¹ : Rˣ) : R) * ((u : R) - 1)) := by
      rw [mul_sub, Units.inv_mul]; ring
    rw [h]
    exact (u⁻¹.isUnit.mul hu).neg
  rw [EdgeTwist.ofCocycle_inv]
  constructor <;> intro V U γ hV hxV hU hUV hγ <;>
    rw [show ∀ v : Rˣ, ∏ i, (EdgeTwist.ofCocycle v φ hφ).val (γ i) = v ^ ∑ i, φ (γ i) from
      fun v ↦ by simp [EdgeTwist.ofCocycle, Fin.prod_univ_four, Fin.sum_univ_four, zpow_add]] <;>
    rcases Int.isUnit_iff.1 (hn V U γ hV ⟨x, hxV, hx⟩ hU hUV hγ) with h | h <;> rw [h]
  · simpa using hu
  · simpa using hu'
  · simpa using hu'
  · simpa using hu

namespace LaurentQuotient

open Polynomial

/-- The root of a polynomial that does not vanish at `1` differs from `1` by a unit. -/
lemma isUnit_rootUnit_sub_one {G : ℚ[X]} (h0 : G.coeff 0 ≠ 0) (h1 : G.eval 1 ≠ 0) :
    IsUnit ((rootUnit h0 : AdjoinRoot G) - 1) := by
  obtain ⟨q, hq⟩ : Polynomial.X - Polynomial.C 1 ∣ G - Polynomial.C (G.eval 1) :=
    dvd_iff_isRoot.2 (by simp)
  refine IsUnit.of_mul_eq_one (AdjoinRoot.mk G (-(Polynomial.C (G.eval 1)⁻¹ * q))) ?_
  show (AdjoinRoot.root G - 1) * _ = 1
  rw [AdjoinRoot.root, ← map_one (AdjoinRoot.mk G), ← map_sub, ← map_mul, AdjoinRoot.mk_eq_mk]
  refine ⟨-Polynomial.C (G.eval 1)⁻¹, ?_⟩
  have hC : Polynomial.C (G.eval 1)⁻¹ * Polynomial.C (G.eval 1) = (1 : ℚ[X]) := by
    rw [← map_mul, inv_mul_cancel₀ h1, map_one]
  rw [Polynomial.C_1] at hq
  linear_combination Polynomial.C (G.eval 1)⁻¹ * hq + hC

end LaurentQuotient

end Canon
