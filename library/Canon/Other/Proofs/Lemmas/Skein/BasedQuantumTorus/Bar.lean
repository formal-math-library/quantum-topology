import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.CoefficientMap

/-!
# The bar involution of a quantum torus

A ring map of the coefficients that inverts the parameter gives, for a skew matrix, a semilinear
ring map of the quantum torus to its opposite which fixes every monomial.

## Main results

* `Canon.BasedQuantumTorus.exists_barHom`
-/

noncomputable section

open Matrix MulOpposite

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {u : Rˣ} {L : Matrix ι ι ℤ}

/-- The bar involution: it applies `σ` to the coefficients of the monomials. -/
theorem exists_barHom (hL : ∀ i j, L i j = -L j i) (σ : R →+* R)
    (hσ : Units.map (σ : R →* R) u = u⁻¹) :
    ∃ Θ : BasedQuantumTorus u L →+* (BasedQuantumTorus u L)ᵐᵒᵖ,
      (∀ r, Θ (algebraMap R _ r) = op (algebraMap R _ (σ r))) ∧
      (∀ a, Θ (monomial u L a) = op (monomial u L a)) ∧
      ∀ y a, (basis u L).repr (unop (Θ y)) a = σ ((basis u L).repr y a) := by
  classical
  have hswap : ∀ a b : ι → ℤ, b ⬝ᵥ L *ᵥ a = -(a ⬝ᵥ L *ᵥ b) := fun a b => by
    have hT : Lᵀ = -L := Matrix.ext fun i j => hL j i
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]
  let f : BasedQuantumTorus u⁻¹ L →ₐ[R] (BasedQuantumTorus u L)ᵐᵒᵖ :=
    lift (fun a => op (monomial u L a)) (by simp) fun a b => by
      rw [← op_mul, monomial_mul_monomial, hswap a b, inv_zpow', add_comm, op_smul]
  let Θ := f.toRingHom.comp (coeffMap σ hσ)
  have hmon : ∀ r a, Θ (r • monomial u L a) = op (σ r • monomial u L a) := fun r a => by
    show f (coeffMap σ hσ (r • monomial u L a)) = _
    rw [coeffMap_smul, coeffMap_monomial, map_smul, lift_monomial, op_smul]
  refine ⟨Θ, fun r => ?_, fun a => by simpa using hmon 1 a, fun y a => ?_⟩
  · simpa [Algebra.algebraMap_eq_smul_one] using hmon r 0
  · induction mem_span_monomial u L y using Submodule.span_induction with
    | zero => simp
    | mem _ h =>
      obtain ⟨b, rfl⟩ := h
      rw [show Θ (monomial u L b) = op (monomial u L b) by simpa using hmon 1 b, unop_op,
        basis_repr_monomial, Finsupp.single_apply]
      split_ifs <;> simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul r x _ hx =>
      rw [Algebra.smul_def, map_mul, show Θ (algebraMap R _ r) = op (algebraMap R _ (σ r)) by
        simpa [Algebra.algebraMap_eq_smul_one] using hmon r 0, unop_mul, unop_op,
        ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
      simp [hx]

end Canon.BasedQuantumTorus
