/-
The isomorphism of a finite-dimensional Hopf algebra with its dual space given by a left integral,
and the dual left integral.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.LarsonSweedler

/-!
# Dual integrals

Let `H` be a finite-dimensional Hopf algebra over a field and `φ` a nonzero left integral on `H`.
By the theorem of Larson and Sweedler `φ` is a non-degenerate functional, so `H` is a Frobenius
algebra.

* `Published3.integralEquiv`: the isomorphism `x ↦ φ(· x)` from `H` to its dual space.
* `Published3.dualIntegral`: the left integral `Λ` in `H` with `φ Λ = 1`.
-/

namespace Published3

open Coalgebra HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The isomorphism `Φ₂` from a finite-dimensional Hopf algebra `H` to its dual space that a nonzero
left integral `φ` on `H` gives: it sends `x` to the functional `y ↦ φ (y * x)`.

See more: muger-subfactors-categories-i p.39
See more: muger-subfactors-categories-i p.40
See more: egno-tensor-categories p.192 -/
noncomputable def integralEquiv (φ : H →ₗ[k] k) (hφ : Hopf.IsLeftIntegralOn k φ) (h0 : φ ≠ 0) :
    H ≃ₗ[k] Module.Dual k H :=
  LinearEquiv.ofInjectiveOfFinrankEq ((LinearMap.mul k H).flip.compr₂ φ)
    (by
      have hψ := Hopf.mulLeft_apply_bijective (φ := φ ∘ₗ antipode k)
        (fun h => h0 (Hopf.comp_antipode_injective (by simpa using h)))
        (Hopf.rightIntegralOn_comp_antipode hφ)
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (Hopf.antipode_bijective k H).2 x
      rw [hψ.1 (a₂ := 0) (by
        ext z
        have h1 := LinearMap.congr_fun hx (antipode k z)
        simpa [antipode_mul_antidistrib] using h1) (a₁ := y), map_zero])
    Subspace.dual_finrank_eq.symm

/-- The dual integral of a nonzero left integral `φ` on a finite-dimensional Hopf algebra `H`: the
left integral `Λ` in `H` that is normalised by `φ Λ = 1`.  It is given here as the element that the
isomorphism `x ↦ φ(· x)` sends to the counit, so `φ (y * Λ) = ε y` for every `y`.

See more: muger-subfactors-categories-i p.42 -/
noncomputable def dualIntegral (φ : H →ₗ[k] k) (hφ : Hopf.IsLeftIntegralOn k φ) (h0 : φ ≠ 0) : H :=
  (integralEquiv φ hφ h0).symm counit

end Published3
