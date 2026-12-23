import Canon.RepresentationTheory.QuantumGroup.SlTwo.SigmaAntiautomorphism
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RhoAntiautomorphism
import Canon.Lemmas.QuantumGroup.RatFuncInv

/-!
# Tests for the antiautomorphism `σ` of `U_q(sl₂)`

The values on the generators and on products, linearity, being an involution and uniqueness;
the case of the indeterminate over `ℚ(q)`, with maps that fail to be `σ`: the identity, and the
antiautomorphism `ρ`.
-/

namespace QuantumGroup.Uqsl2.SigmaSanity

noncomputable section

universe u

open MulOpposite

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The generator `E`. -/
abbrev genE : Uqsl2 q := UqAt.gen _ 1 q (.E ())

/-- The generator `F`. -/
abbrev genF : Uqsl2 q := UqAt.gen _ 1 q (.F ())

/-- The generator `K`. -/
abbrev genK : Uqsl2 q := UqAt.gen _ 1 q (.K ())

/-- The generator `K⁻¹`. -/
abbrev genKinv : Uqsl2 q := UqAt.gen _ 1 q (.Kinv ())

theorem sigma_E : sigma q (genE q) = op (genE q) := sigmaHom_gen q _
theorem sigma_F : sigma q (genF q) = op (genF q) := sigmaHom_gen q _
theorem sigma_K : sigma q (genK q) = op (genKinv q) := sigmaHom_gen q _
theorem sigma_Kinv : sigma q (genKinv q) = op (genK q) := sigmaHom_gen q _

/-- `σ` reverses products. -/
theorem sigma_mul (x y : Uqsl2 q) :
    (sigma q (x * y)).unop = (sigma q y).unop * (sigma q x).unop := by
  rw [map_mul, unop_mul]

/-- `σ` is linear, with no conjugation of scalars. -/
theorem sigma_smul (c : k) (x : Uqsl2 q) : (sigma q (c • x)).unop = c • (sigma q x).unop := by
  rw [map_smul, unop_smul]

/-- `σ (E F) = F E`. -/
theorem sigma_E_mul_F : (sigma q ((genE q) * (genF q))).unop = (genF q) * (genE q) := by
  rw [sigma_mul, sigma_E, sigma_F, unop_op, unop_op]

/-- `σ (K E) = E K⁻¹`. -/
theorem sigma_K_mul_E : (sigma q ((genK q) * (genE q))).unop = (genE q) * (genKinv q) := by
  rw [sigma_mul, sigma_E, sigma_K, unop_op, unop_op]

/-- `σ` is an involution. -/
theorem sigma_sigma (x : Uqsl2 q) : (sigma q (sigma q x).unop).unop = x :=
  sigmaHom_sigmaHom q x

/-- An algebra isomorphism with the opposite algebra that keeps `E`, `F` and sends `K` to
`K⁻¹` is `σ`: the source's definition by properties gives this map back. -/
theorem eq_sigma (φ : Uqsl2 q ≃ₐ[k] (Uqsl2 q)ᵐᵒᵖ) (hE : φ (genE q) = op (genE q))
    (hF : φ (genF q) = op (genF q))
    (hK : φ (genK q) = op (genKinv q)) : φ = sigma q := by
  have hKinv : φ (genKinv q) = op (genK q) := by
    have h1 : φ (genKinv q) * φ (genK q) = 1 := by rw [← map_mul, gen_Kinv_mul_gen_K, map_one]
    have h2 : op (genKinv q) * op (genK q) = 1 := by rw [← op_mul, gen_K_mul_gen_Kinv, op_one]
    calc φ (genKinv q) = φ (genKinv q) * (φ (genK q) * op (genK q)) := by rw [hK, h2, mul_one]
      _ = op (genK q) := by rw [← mul_assoc, h1, one_mul]
  refine AlgEquiv.coe_toAlgHom_injective (Presentation.algHom_ext q ?_)
  rintro (⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩)
  · exact hE.trans (sigma_E q).symm
  · exact hF.trans (sigma_F q).symm
  · exact hK.trans (sigma_K q).symm
  · exact hKinv.trans (sigma_Kinv q).symm

section Indeterminate

/-- The passage's case: `σ E = E` in `U_q(sl₂)` over `ℚ(q)`. -/
theorem sigma_indeterminate_E :
    sigma indeterminate (UqAt.gen _ 1 indeterminate (.E ())) =
      op (UqAt.gen _ 1 indeterminate (.E ())) :=
  sigma_E indeterminate

/-- The passage's case: `σ F = F` in `U_q(sl₂)` over `ℚ(q)`. -/
theorem sigma_indeterminate_F :
    sigma indeterminate (UqAt.gen _ 1 indeterminate (.F ())) =
      op (UqAt.gen _ 1 indeterminate (.F ())) :=
  sigma_F indeterminate

/-- In the passage's case `K` is moved: `σ K ≠ K`. -/
theorem sigma_K_ne :
    (sigma indeterminate (UqAt.gen _ 1 indeterminate (.K ()))).unop ≠
      UqAt.gen _ 1 indeterminate (.K ()) := by
  rw [sigma_K, unop_op]
  refine (gen_K_ne_gen_Kinv indeterminate ?_).symm
  intro h
  have h' : (RatFunc.X : RatFunc ℚ) = RatFunc.X⁻¹ := by simpa [indeterminate] using h
  refine ratFunc_X_pow_ne_one (n := 2) two_ne_zero ?_
  rw [sq]
  nth_rewrite 2 [h']
  exact mul_inv_cancel₀ RatFunc.X_ne_zero

/-- What fails: the identity is not `σ`. -/
theorem sigma_unop_ne_id : (fun x => (sigma indeterminate x).unop) ≠ id := fun h =>
  sigma_K_ne (congrFun h _)

/-- `σ` differs from the antiautomorphism `ρ`, which fixes `K`. -/
theorem sigma_unop_ne_rho : (fun x => (sigma indeterminate x).unop) ≠ rho := fun h =>
  sigma_K_ne ((congrFun h _).trans existsUnique_isRhoAntiautomorphism.choose_spec.1.map_K)

/-- In the passage's case `σ` is bijective, linear over `ℚ(q)` and reverses products. -/
example : Function.Bijective fun x => (sigma indeterminate x).unop :=
  unop_bijective.comp (sigma indeterminate).bijective

end Indeterminate

end

end QuantumGroup.Uqsl2.SigmaSanity
