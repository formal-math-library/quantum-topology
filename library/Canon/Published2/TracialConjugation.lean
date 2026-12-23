import Canon.Published2.GNS

/-!
# The conjugation of the Hilbert space of a trace

Let `τ` be a tracial state on a `*`-algebra `A`.  As `τ (a a*) = τ (a* a)`, the involution of `A`
keeps the norm of the Hilbert space `L²(A, τ)`, and extends to an antiunitary operator `J` on it.
Conjugation by `J` exchanges the left and the right multiplications.

## Main definition

* `Published2.TracialState.conjugation τ`: the antiunitary operator `J`.
-/

namespace Published2.TracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)

/-- The involution of the algebra keeps the norm of `L²(A, τ)`. -/
theorem norm_toL2_star (a : A) : ‖τ.toL2 (star a)‖ = ‖τ.toL2 a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, τ.norm_toL2_sq,
    τ.norm_toL2_sq, star_star]
  exact τ.map_mul_comm a (star a)

/-- The **conjugation** `J` of the Hilbert space `L²(A, τ)` of a tracial state `τ`: the antiunitary
operator, conjugate linear and isometric, that sends the class of `a` to the class of `a*`.

See more: banica-principles-operator-algebras p.235 -/
noncomputable def conjugation : τ.L2 ≃ₛₗᵢ[starRingEnd ℂ] τ.L2 :=
  (starLinearEquiv ℂ (A := A)).extendOfIsometry τ.toL2 τ.toL2 τ.denseRange_toL2 τ.denseRange_toL2
    τ.norm_toL2_star

@[simp]
theorem conjugation_toL2 (a : A) : τ.conjugation (τ.toL2 a) = τ.toL2 (star a) :=
  LinearEquiv.extendOfIsometry_eq (starLinearEquiv ℂ (A := A)) τ.toL2 τ.toL2 τ.denseRange_toL2
    τ.denseRange_toL2 τ.norm_toL2_star a

end Published2.TracialState
