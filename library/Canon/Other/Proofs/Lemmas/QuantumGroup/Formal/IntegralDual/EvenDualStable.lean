import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.HalfExchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.AntipodeImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenTriangular

/-!
# Stability of the even dual lattice

The integral form preserves the spans of the even monomials and of the dual family, and its
elements are adjoint to antipodes for the clasp form, so it preserves the even dual lattice. As
`x v = ∑ (x₍₁₎ ▷ v) x₍₂₎` for `x` in `V⁺`, the lattice is then closed under products.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 5.18.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.adjoint_mem_evenDualLattice`: stability.
* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_evenDualLattice`: products.
-/

open scoped Pointwise

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The adjoint action of the integral form preserves the even dual lattice. -/
theorem adjoint_mem_evenDualLattice (h : IsStandardData D d w) {a x : FormalQuantumGroup D.a d}
    (ha : a ∈ integralForm D.a d) (hx : x ∈ evenDualLattice D d w) :
    h.adjoint a x ∈ evenDualLattice D d w := by
  obtain ⟨b, hb, rfl⟩ := h.exists_antipode_eq_of_mem_integralForm ha
  exact h.map_mem_evenDualLattice _ (h.adjoint b)
    (fun J ↦ h.adjoint_mem_integralSpan_evenMonomial ha (Submodule.subset_span ⟨J, rfl⟩))
    (fun K ↦ h.adjoint_mem_integralSpan_evenDualMonomial hb (Submodule.subset_span ⟨K, rfl⟩))
    (fun _ _ hy _ hz ↦ IsClaspValue.adjoint h b hy hz) hx

/-- The even dual lattice is closed under products. -/
theorem mul_mem_evenDualLattice (h : IsStandardData D d w) {x y : FormalQuantumGroup D.a d}
    (hx : x ∈ evenDualLattice D d w) (hy : y ∈ evenDualLattice D d w) :
    x * y ∈ evenDualLattice D d w := by
  refine h.evenDualLattice_mul_le (Submodule.mul_le.2 fun p hp v hv ↦ ?_)
    (Submodule.mul_mem_mul hx hy)
  refine Submodule.span_le.2 ?_ (h.mul_mem_span_adjoint_mul hp v)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h.evenDualLattice_mul_positiveHalf_le
    (Submodule.mul_mem_mul (h.adjoint_mem_evenDualLattice ha hv) hb)

end Canon.FormalQuantumGroup.IsStandardData

end
