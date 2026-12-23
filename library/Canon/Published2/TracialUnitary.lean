import Canon.Published2.GNS

/-!
# The unitary of an isomorphism that preserves a functional

A `*`-isomorphism of `A` onto `B` that carries an admissible functional `φ` of `A` to one of `B`
keeps the norm of the Hilbert spaces of the functionals, and extends to a unitary between them.  In
particular this holds for a trace preserving isomorphism of finite von Neumann algebras.

## Main definition

* `Published2.AdmissibleFunctional.congrL2 e h`: the unitary of the isomorphism `e`.
-/

namespace Published2.AdmissibleFunctional

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {φ : AdmissibleFunctional A} {ψ : AdmissibleFunctional B}

/-- An isomorphism that preserves the functionals keeps the norm. -/
theorem norm_toL2_map (e : A ≃⋆ₐ[ℂ] B) (h : ∀ a, ψ (e a) = φ a) (a : A) :
    ‖ψ.toL2 (e a)‖ = ‖φ.toL2 a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, ψ.norm_toL2_sq,
    φ.norm_toL2_sq, ← map_star, ← map_mul, h]

/-- The **unitary** `L²(A, φ) ≃ L²(B, ψ)` of a `*`-isomorphism `e` of `A` onto `B` with
`ψ (e a) = φ a` for all `a`: it sends the class of `a` to the class of `e a`.

See more: standard textbooks -/
noncomputable def congrL2 (e : A ≃⋆ₐ[ℂ] B) (h : ∀ a, ψ (e a) = φ a) : φ.L2 ≃ₗᵢ[ℂ] ψ.L2 :=
  (AlgEquivClass.toAlgEquiv e).toLinearEquiv.extendOfIsometry φ.toL2 ψ.toL2 φ.denseRange_toL2
    ψ.denseRange_toL2 (norm_toL2_map e h)

@[simp]
theorem congrL2_toL2 (e : A ≃⋆ₐ[ℂ] B) (h : ∀ a, ψ (e a) = φ a) (a : A) :
    congrL2 e h (φ.toL2 a) = ψ.toL2 (e a) :=
  LinearEquiv.extendOfIsometry_eq (AlgEquivClass.toAlgEquiv e).toLinearEquiv φ.toL2 ψ.toL2
    φ.denseRange_toL2 ψ.denseRange_toL2 (norm_toL2_map e h) a

end Published2.AdmissibleFunctional
